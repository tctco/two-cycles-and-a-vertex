import Std
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ClusterFourLower
abbrev Score := Option Int
abbrev Row := Fin 24 → Score
abbrev Inputs := Fin 3 → Row
abbrev Term := Int × List (Fin 3 × Fin 24)
def sle : Score → Score → Prop
  | none, _ => True
  | some _, none => False
  | some x, some y => x ≤ y
instance (a b : Score) : Decidable (sle a b) := by cases a <;> cases b <;> simp [sle] <;> infer_instance
def sadd : Score → Score → Score
  | some x, some y => some (x+y)
  | _, _ => none
def smax : Score → Score → Score
  | none, b => b
  | a, none => a
  | some a, some b => some (max a b)
theorem sle_trans {a b c : Score} (h : sle a b) (h' : sle b c) : sle a c := by
  cases a <;> cases b <;> cases c <;> simp_all [sle] <;> omega
theorem sadd_mono {a b c d : Score} (h : sle a c) (h' : sle b d) : sle (sadd a b) (sadd c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [sle,sadd] <;> omega
theorem smax_mono {a b c d : Score} (h : sle a c) (h' : sle b d) : sle (smax a b) (smax c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [sle,smax] <;> omega
def rowLe (a b : Row) : Prop := ∀ s, sle (a s) (b s)
instance (a b : Row) : Decidable (rowLe a b) := by unfold rowLe; infer_instance
def inputsLe (a b : Inputs) : Prop := ∀ i, rowLe (a i) (b i)
def evalList (r : Inputs) : List (Fin 3 × Fin 24) → Score
  | [] => some 0
  | (i,j)::xs => sadd (r i j) (evalList r xs)
def evalTerm (r : Inputs) (t : Term) : Score := sadd (some t.1) (evalList r t.2)
def evalTerms (r : Inputs) : List Term → Score
  | [] => none
  | t::ts => smax (evalTerm r t) (evalTerms r ts)
theorem evalList_mono {a b : Inputs} (h : inputsLe a b) (l : List (Fin 3 × Fin 24)) : sle (evalList a l) (evalList b l) := by
  induction l with
  | nil => simp [evalList,sle]
  | cons p l ih => obtain ⟨i,j⟩ := p; exact sadd_mono (h i j) ih
theorem evalTerm_mono {a b : Inputs} (h : inputsLe a b) (t : Term) : sle (evalTerm a t) (evalTerm b t) := by
  apply sadd_mono
  · simp [sle]
  · exact evalList_mono h t.2
theorem evalTerms_mono {a b : Inputs} (h : inputsLe a b) (l : List Term) : sle (evalTerms a l) (evalTerms b l) := by
  induction l with
  | nil => simp [evalTerms,sle]
  | cons t ts ih => exact smax_mono (evalTerm_mono h t) ih
def evalRow (ts : Array (List Term)) (r : Inputs) : Row := fun i => evalTerms r (ts[i.val]!)
theorem evalRow_mono {a b : Inputs} (h : inputsLe a b) (ts : Array (List Term)) : rowLe (evalRow ts a) (evalRow ts b) := by
  intro i; exact evalTerms_mono h (ts[i.val]!)
def zero : Row := fun _ => some 0
def inputs (a b c : Row) : Inputs := fun i => if i = 0 then a else if i = 1 then b else c
theorem inputs_mono {a b c a' b' c' : Row} (ha : rowLe a a') (hb : rowLe b b') (hc : rowLe c c') : inputsLe (inputs a b c) (inputs a' b' c') := by
  intro i; simp only [inputs]; split <;> rename_i hh
  · exact ha
  · split
    · exact hb
    · exact hc
def rowLe_refl (a : Row) : rowLe a a := by intro i; cases a i <;> simp [sle]
def parTerms : Array (List Term) := #[
  [(0, [(0, 0), (1, 0)])],
  [(0, [(0, 1), (1, 1)])],
  [(0, [(0, 1), (1, 1)]), (0, [(0, 1), (1, 2)]), (0, [(0, 2), (1, 1)])],
  [(0, [(0, 1), (1, 1)]), (0, [(0, 1), (1, 2)]), (0, [(0, 1), (1, 3)]), (0, [(0, 2), (1, 1)]), (0, [(0, 2), (1, 2)]), (0, [(0, 3), (1, 1)])],
  [(0, [(0, 1), (1, 1)]), (0, [(0, 1), (1, 2)]), (0, [(0, 1), (1, 3)]), (0, [(0, 1), (1, 4)]), (0, [(0, 2), (1, 1)]), (0, [(0, 2), (1, 2)]), (0, [(0, 2), (1, 3)]), (0, [(0, 3), (1, 1)]), (0, [(0, 3), (1, 2)]), (0, [(0, 4), (1, 1)])],
  [(0, [(0, 5), (1, 5)])],
  [(0, [(0, 5), (1, 5)]), (0, [(0, 5), (1, 6)]), (0, [(0, 6), (1, 5)])],
  [(0, [(0, 5), (1, 5)]), (0, [(0, 5), (1, 6)]), (0, [(0, 5), (1, 7)]), (0, [(0, 6), (1, 5)]), (0, [(0, 6), (1, 6)]), (0, [(0, 7), (1, 5)])],
  [(0, [(0, 5), (1, 5)]), (0, [(0, 5), (1, 6)]), (0, [(0, 5), (1, 7)]), (0, [(0, 5), (1, 8)]), (0, [(0, 6), (1, 5)]), (0, [(0, 6), (1, 6)]), (0, [(0, 6), (1, 7)]), (0, [(0, 7), (1, 5)]), (0, [(0, 7), (1, 6)]), (0, [(0, 8), (1, 5)])],
  [(0, [(0, 9), (1, 9)])],
  [(0, [(0, 9), (1, 9)]), (0, [(0, 9), (1, 10)]), (0, [(0, 10), (1, 9)])],
  [(0, [(0, 9), (1, 9)]), (0, [(0, 9), (1, 10)]), (0, [(0, 9), (1, 11)]), (0, [(0, 10), (1, 9)]), (0, [(0, 10), (1, 10)]), (0, [(0, 11), (1, 9)])],
  [(0, [(0, 12), (1, 12)])],
  [(0, [(0, 12), (1, 12)]), (0, [(0, 12), (1, 13)]), (0, [(0, 13), (1, 12)])],
  [(0, [(0, 12), (1, 12)]), (0, [(0, 12), (1, 13)]), (0, [(0, 12), (1, 14)]), (0, [(0, 13), (1, 12)]), (0, [(0, 13), (1, 13)]), (0, [(0, 14), (1, 12)])],
  [(0, [(0, 12), (1, 12)]), (0, [(0, 12), (1, 13)]), (0, [(0, 12), (1, 14)]), (0, [(0, 12), (1, 15)]), (0, [(0, 13), (1, 12)]), (0, [(0, 13), (1, 13)]), (0, [(0, 13), (1, 14)]), (0, [(0, 14), (1, 12)]), (0, [(0, 14), (1, 13)]), (0, [(0, 15), (1, 12)])],
  [(0, [(0, 16), (1, 16)])],
  [(0, [(0, 16), (1, 16)]), (0, [(0, 16), (1, 17)]), (0, [(0, 17), (1, 16)])],
  [(0, [(0, 16), (1, 16)]), (0, [(0, 16), (1, 17)]), (0, [(0, 16), (1, 18)]), (0, [(0, 17), (1, 16)]), (0, [(0, 17), (1, 17)]), (0, [(0, 18), (1, 16)])],
  [(0, [(0, 19), (1, 19)])],
  [(0, [(0, 19), (1, 19)]), (0, [(0, 19), (1, 20)]), (0, [(0, 20), (1, 19)])],
  [(0, [(0, 19), (1, 19)]), (0, [(0, 19), (1, 20)]), (0, [(0, 19), (1, 21)]), (0, [(0, 20), (1, 19)]), (0, [(0, 20), (1, 20)]), (0, [(0, 21), (1, 19)])],
  [(0, [(0, 22), (1, 22)])],
  [(0, [(0, 22), (1, 22)]), (0, [(0, 22), (1, 23)]), (0, [(0, 23), (1, 22)])]
]
def introTerms : Array (List Term) := #[
  [(-13, [(0, 0), (1, 0), (2, 0)]), (12, [(0, 12), (1, 12), (2, 12)]), (12, [(0, 12), (1, 12), (2, 13)]), (12, [(0, 12), (1, 12), (2, 14)]), (12, [(0, 12), (1, 12), (2, 15)]), (12, [(0, 12), (1, 13), (2, 12)]), (12, [(0, 12), (1, 13), (2, 13)]), (12, [(0, 12), (1, 13), (2, 14)]), (12, [(0, 12), (1, 14), (2, 12)]), (12, [(0, 12), (1, 14), (2, 13)]), (12, [(0, 12), (1, 15), (2, 12)]), (12, [(0, 13), (1, 12), (2, 12)]), (12, [(0, 13), (1, 12), (2, 13)]), (12, [(0, 13), (1, 12), (2, 14)]), (12, [(0, 13), (1, 13), (2, 12)]), (12, [(0, 13), (1, 13), (2, 13)]), (12, [(0, 13), (1, 14), (2, 12)]), (12, [(0, 14), (1, 12), (2, 12)]), (12, [(0, 14), (1, 12), (2, 13)]), (12, [(0, 14), (1, 13), (2, 12)]), (12, [(0, 15), (1, 12), (2, 12)])],
  [(-13, [(0, 0), (1, 1), (2, 1)])],
  [(-13, [(0, 0), (1, 1), (2, 1)]), (-13, [(0, 0), (1, 1), (2, 2)]), (-13, [(0, 0), (1, 2), (2, 1)]), (-13, [(0, 0), (1, 1), (2, 1)]), (12, [(0, 12), (1, 16), (2, 16)])],
  [(-13, [(0, 0), (1, 1), (2, 1)]), (-13, [(0, 0), (1, 1), (2, 2)]), (-13, [(0, 0), (1, 1), (2, 3)]), (-13, [(0, 0), (1, 2), (2, 1)]), (-13, [(0, 0), (1, 2), (2, 2)]), (-13, [(0, 0), (1, 3), (2, 1)]), (-13, [(0, 0), (1, 1), (2, 1)]), (-13, [(0, 0), (1, 1), (2, 2)]), (-13, [(0, 0), (1, 2), (2, 1)]), (-13, [(0, 0), (1, 1), (2, 1)]), (12, [(0, 12), (1, 16), (2, 16)]), (12, [(0, 12), (1, 16), (2, 17)]), (12, [(0, 12), (1, 17), (2, 16)]), (12, [(0, 13), (1, 16), (2, 16)])],
  [(-13, [(0, 0), (1, 1), (2, 1)]), (-13, [(0, 0), (1, 1), (2, 2)]), (-13, [(0, 0), (1, 1), (2, 3)]), (-13, [(0, 0), (1, 1), (2, 4)]), (-13, [(0, 0), (1, 2), (2, 1)]), (-13, [(0, 0), (1, 2), (2, 2)]), (-13, [(0, 0), (1, 2), (2, 3)]), (-13, [(0, 0), (1, 3), (2, 1)]), (-13, [(0, 0), (1, 3), (2, 2)]), (-13, [(0, 0), (1, 4), (2, 1)]), (-13, [(0, 0), (1, 1), (2, 1)]), (-13, [(0, 0), (1, 1), (2, 2)]), (-13, [(0, 0), (1, 1), (2, 3)]), (-13, [(0, 0), (1, 2), (2, 1)]), (-13, [(0, 0), (1, 2), (2, 2)]), (-13, [(0, 0), (1, 3), (2, 1)]), (-13, [(0, 0), (1, 1), (2, 1)]), (-13, [(0, 0), (1, 1), (2, 2)]), (-13, [(0, 0), (1, 2), (2, 1)]), (-13, [(0, 0), (1, 1), (2, 1)]), (12, [(0, 12), (1, 16), (2, 16)]), (12, [(0, 12), (1, 16), (2, 17)]), (12, [(0, 12), (1, 16), (2, 18)]), (12, [(0, 12), (1, 17), (2, 16)]), (12, [(0, 12), (1, 17), (2, 17)]), (12, [(0, 12), (1, 18), (2, 16)]), (12, [(0, 13), (1, 16), (2, 16)]), (12, [(0, 13), (1, 16), (2, 17)]), (12, [(0, 13), (1, 17), (2, 16)]), (12, [(0, 14), (1, 16), (2, 16)])],
  [(-13, [(0, 1), (1, 0), (2, 5)])],
  [(-13, [(0, 1), (1, 0), (2, 5)]), (-13, [(0, 1), (1, 0), (2, 6)]), (-13, [(0, 1), (1, 0), (2, 5)]), (-13, [(0, 2), (1, 0), (2, 5)]), (12, [(0, 16), (1, 12), (2, 19)])],
  [(-13, [(0, 1), (1, 0), (2, 5)]), (-13, [(0, 1), (1, 0), (2, 6)]), (-13, [(0, 1), (1, 0), (2, 7)]), (-13, [(0, 1), (1, 0), (2, 5)]), (-13, [(0, 1), (1, 0), (2, 6)]), (-13, [(0, 1), (1, 0), (2, 5)]), (-13, [(0, 2), (1, 0), (2, 5)]), (-13, [(0, 2), (1, 0), (2, 6)]), (-13, [(0, 2), (1, 0), (2, 5)]), (-13, [(0, 3), (1, 0), (2, 5)]), (12, [(0, 16), (1, 12), (2, 19)]), (12, [(0, 16), (1, 12), (2, 20)]), (12, [(0, 16), (1, 13), (2, 19)]), (12, [(0, 17), (1, 12), (2, 19)])],
  [(-13, [(0, 1), (1, 0), (2, 5)]), (-13, [(0, 1), (1, 0), (2, 6)]), (-13, [(0, 1), (1, 0), (2, 7)]), (-13, [(0, 1), (1, 0), (2, 8)]), (-13, [(0, 1), (1, 0), (2, 5)]), (-13, [(0, 1), (1, 0), (2, 6)]), (-13, [(0, 1), (1, 0), (2, 7)]), (-13, [(0, 1), (1, 0), (2, 5)]), (-13, [(0, 1), (1, 0), (2, 6)]), (-13, [(0, 1), (1, 0), (2, 5)]), (-13, [(0, 2), (1, 0), (2, 5)]), (-13, [(0, 2), (1, 0), (2, 6)]), (-13, [(0, 2), (1, 0), (2, 7)]), (-13, [(0, 2), (1, 0), (2, 5)]), (-13, [(0, 2), (1, 0), (2, 6)]), (-13, [(0, 2), (1, 0), (2, 5)]), (-13, [(0, 3), (1, 0), (2, 5)]), (-13, [(0, 3), (1, 0), (2, 6)]), (-13, [(0, 3), (1, 0), (2, 5)]), (-13, [(0, 4), (1, 0), (2, 5)]), (12, [(0, 16), (1, 12), (2, 19)]), (12, [(0, 16), (1, 12), (2, 20)]), (12, [(0, 16), (1, 12), (2, 21)]), (12, [(0, 16), (1, 13), (2, 19)]), (12, [(0, 16), (1, 13), (2, 20)]), (12, [(0, 16), (1, 14), (2, 19)]), (12, [(0, 17), (1, 12), (2, 19)]), (12, [(0, 17), (1, 12), (2, 20)]), (12, [(0, 17), (1, 13), (2, 19)]), (12, [(0, 18), (1, 12), (2, 19)])],
  [(-13, [(0, 1), (1, 1), (2, 9)])],
  [(-13, [(0, 1), (1, 1), (2, 9)]), (-13, [(0, 1), (1, 1), (2, 10)]), (-13, [(0, 1), (1, 2), (2, 9)]), (-13, [(0, 2), (1, 1), (2, 9)]), (12, [(0, 16), (1, 16), (2, 22)])],
  [(-13, [(0, 1), (1, 1), (2, 9)]), (-13, [(0, 1), (1, 1), (2, 10)]), (-13, [(0, 1), (1, 1), (2, 11)]), (-13, [(0, 1), (1, 2), (2, 9)]), (-13, [(0, 1), (1, 2), (2, 10)]), (-13, [(0, 1), (1, 3), (2, 9)]), (-13, [(0, 2), (1, 1), (2, 9)]), (-13, [(0, 2), (1, 1), (2, 10)]), (-13, [(0, 2), (1, 2), (2, 9)]), (-13, [(0, 3), (1, 1), (2, 9)]), (12, [(0, 16), (1, 16), (2, 22)]), (12, [(0, 16), (1, 16), (2, 23)]), (12, [(0, 16), (1, 17), (2, 22)]), (12, [(0, 17), (1, 16), (2, 22)])],
  [(-13, [(0, 5), (1, 5), (2, 0)])],
  [(-13, [(0, 5), (1, 5), (2, 0)]), (-13, [(0, 5), (1, 5), (2, 0)]), (-13, [(0, 5), (1, 6), (2, 0)]), (-13, [(0, 6), (1, 5), (2, 0)]), (12, [(0, 19), (1, 19), (2, 12)])],
  [(-13, [(0, 5), (1, 5), (2, 0)]), (-13, [(0, 5), (1, 5), (2, 0)]), (-13, [(0, 5), (1, 5), (2, 0)]), (-13, [(0, 5), (1, 6), (2, 0)]), (-13, [(0, 5), (1, 6), (2, 0)]), (-13, [(0, 5), (1, 7), (2, 0)]), (-13, [(0, 6), (1, 5), (2, 0)]), (-13, [(0, 6), (1, 5), (2, 0)]), (-13, [(0, 6), (1, 6), (2, 0)]), (-13, [(0, 7), (1, 5), (2, 0)]), (12, [(0, 19), (1, 19), (2, 12)]), (12, [(0, 19), (1, 19), (2, 13)]), (12, [(0, 19), (1, 20), (2, 12)]), (12, [(0, 20), (1, 19), (2, 12)])],
  [(-13, [(0, 5), (1, 5), (2, 0)]), (-13, [(0, 5), (1, 5), (2, 0)]), (-13, [(0, 5), (1, 5), (2, 0)]), (-13, [(0, 5), (1, 5), (2, 0)]), (-13, [(0, 5), (1, 6), (2, 0)]), (-13, [(0, 5), (1, 6), (2, 0)]), (-13, [(0, 5), (1, 6), (2, 0)]), (-13, [(0, 5), (1, 7), (2, 0)]), (-13, [(0, 5), (1, 7), (2, 0)]), (-13, [(0, 5), (1, 8), (2, 0)]), (-13, [(0, 6), (1, 5), (2, 0)]), (-13, [(0, 6), (1, 5), (2, 0)]), (-13, [(0, 6), (1, 5), (2, 0)]), (-13, [(0, 6), (1, 6), (2, 0)]), (-13, [(0, 6), (1, 6), (2, 0)]), (-13, [(0, 6), (1, 7), (2, 0)]), (-13, [(0, 7), (1, 5), (2, 0)]), (-13, [(0, 7), (1, 5), (2, 0)]), (-13, [(0, 7), (1, 6), (2, 0)]), (-13, [(0, 8), (1, 5), (2, 0)]), (12, [(0, 19), (1, 19), (2, 12)]), (12, [(0, 19), (1, 19), (2, 13)]), (12, [(0, 19), (1, 19), (2, 14)]), (12, [(0, 19), (1, 20), (2, 12)]), (12, [(0, 19), (1, 20), (2, 13)]), (12, [(0, 19), (1, 21), (2, 12)]), (12, [(0, 20), (1, 19), (2, 12)]), (12, [(0, 20), (1, 19), (2, 13)]), (12, [(0, 20), (1, 20), (2, 12)]), (12, [(0, 21), (1, 19), (2, 12)])],
  [(-13, [(0, 5), (1, 9), (2, 1)])],
  [(-13, [(0, 5), (1, 9), (2, 1)]), (-13, [(0, 5), (1, 9), (2, 2)]), (-13, [(0, 5), (1, 10), (2, 1)]), (-13, [(0, 6), (1, 9), (2, 1)]), (12, [(0, 19), (1, 22), (2, 16)])],
  [(-13, [(0, 5), (1, 9), (2, 1)]), (-13, [(0, 5), (1, 9), (2, 2)]), (-13, [(0, 5), (1, 9), (2, 3)]), (-13, [(0, 5), (1, 10), (2, 1)]), (-13, [(0, 5), (1, 10), (2, 2)]), (-13, [(0, 5), (1, 11), (2, 1)]), (-13, [(0, 6), (1, 9), (2, 1)]), (-13, [(0, 6), (1, 9), (2, 2)]), (-13, [(0, 6), (1, 10), (2, 1)]), (-13, [(0, 7), (1, 9), (2, 1)]), (12, [(0, 19), (1, 22), (2, 16)]), (12, [(0, 19), (1, 22), (2, 17)]), (12, [(0, 19), (1, 23), (2, 16)]), (12, [(0, 20), (1, 22), (2, 16)])],
  [(-13, [(0, 9), (1, 5), (2, 5)])],
  [(-13, [(0, 9), (1, 5), (2, 5)]), (-13, [(0, 9), (1, 5), (2, 6)]), (-13, [(0, 9), (1, 6), (2, 5)]), (-13, [(0, 10), (1, 5), (2, 5)]), (12, [(0, 22), (1, 19), (2, 19)])],
  [(-13, [(0, 9), (1, 5), (2, 5)]), (-13, [(0, 9), (1, 5), (2, 6)]), (-13, [(0, 9), (1, 5), (2, 7)]), (-13, [(0, 9), (1, 6), (2, 5)]), (-13, [(0, 9), (1, 6), (2, 6)]), (-13, [(0, 9), (1, 7), (2, 5)]), (-13, [(0, 10), (1, 5), (2, 5)]), (-13, [(0, 10), (1, 5), (2, 6)]), (-13, [(0, 10), (1, 6), (2, 5)]), (-13, [(0, 11), (1, 5), (2, 5)]), (12, [(0, 22), (1, 19), (2, 19)]), (12, [(0, 22), (1, 19), (2, 20)]), (12, [(0, 22), (1, 20), (2, 19)]), (12, [(0, 23), (1, 19), (2, 19)])],
  [(-13, [(0, 9), (1, 9), (2, 9)])],
  [(-13, [(0, 9), (1, 9), (2, 9)]), (-13, [(0, 9), (1, 9), (2, 10)]), (-13, [(0, 9), (1, 10), (2, 9)]), (-13, [(0, 10), (1, 9), (2, 9)]), (12, [(0, 22), (1, 22), (2, 22)])]
]
def certR0 : Array Score := #[some (0), some (0), some (0), some (0), some (0), some (0), some (0), some (0), some (0), some (0), some (0), some (0), some (0), some (0), some (0), some (0), some (0), some (0), some (0), some (0), some (0), some (0), some (0), some (0)]
def certR1 : Array Score := #[some (12), some (-13), some (12), some (12), some (12), some (-13), some (12), some (12), some (12), some (-13), some (12), some (12), some (-13), some (12), some (12), some (12), some (-13), some (12), some (12), some (-13), some (12), some (12), some (-13), some (12)]
def certR2 : Array Score := #[some (17), some (-8), some (17), some (17), some (17), some (-8), some (17), some (17), some (17), some (-33), some (-8), some (17), some (17), some (17), some (17), some (17), some (-8), some (17), some (17), some (-8), some (17), some (17), some (-33), some (-8)]
def certR3 : Array Score := #[some (17), some (-8), some (17), some (17), some (17), some (17), some (17), some (17), some (17), some (-8), some (17), some (17), some (-8), some (17), some (17), some (17), some (-33), some (-8), some (17), some (-8), some (17), some (17), some (-33), some (-8)]
def certR4 : Array Score := #[some (17), some (17), some (17), some (17), some (17), some (-8), some (17), some (17), some (17), some (-8), some (17), some (17), some (-8), some (17), some (17), some (17), some (-8), some (17), some (17), some (-33), some (-8), some (17), some (-33), some (-8)]
def certR5 : Array Score := #[some (20), some (-30), some (-5), some (20), some (20), some (-5), some (20), some (20), some (20), some (-30), some (-5), some (20), some (20), some (20), some (20), some (20), some (-30), some (-5), some (20), some (-5), some (20), some (20), some (-30), some (-5)]
def certR6 : Array Score := #[some (20), some (-30), some (-5), some (20), some (20), some (20), some (20), some (20), some (20), some (-30), some (-5), some (20), some (-5), some (20), some (20), some (20), some (-30), some (-5), some (20), some (-5), some (20), some (20), some (-30), some (-5)]
def certR7 : Array Score := #[some (20), some (-5), some (-5), some (20), some (20), some (-5), some (-5), some (20), some (20), some (-5), some (-5), some (20), some (20), some (20), some (20), some (20), some (-5), some (-5), some (20), some (-5), some (-5), some (20), some (-5), some (-5)]
def certR8 : Array Score := #[some (20), some (-5), some (-5), some (20), some (20), some (-5), some (20), some (20), some (20), some (-30), some (-5), some (20), some (-5), some (20), some (20), some (20), some (-30), some (-5), some (20), some (-5), some (20), some (20), some (-30), some (-5)]
def certR9 : Array Score := #[some (20), some (-5), some (-5), some (20), some (20), some (20), some (20), some (20), some (20), some (-5), some (-5), some (20), some (-5), some (-5), some (20), some (20), some (-5), some (-5), some (20), some (-5), some (-5), some (20), some (-5), some (-5)]
def certR10 : Array Score := #[some (20), some (-5), some (20), some (20), some (20), some (-30), some (-5), some (20), some (20), some (-30), some (-5), some (20), some (20), some (20), some (20), some (20), some (-5), some (20), some (20), some (-30), some (-5), some (20), some (-30), some (-5)]
def certR11 : Array Score := #[some (20), some (-5), some (20), some (20), some (20), some (-5), some (-5), some (20), some (20), some (-30), some (-5), some (20), some (-5), some (20), some (20), some (20), some (-5), some (20), some (20), some (-30), some (-5), some (20), some (-30), some (-5)]
def certR12 : Array Score := #[some (20), some (-5), some (20), some (20), some (20), some (-5), some (20), some (20), some (20), some (-5), some (20), some (20), some (-5), some (-5), some (20), some (20), some (-30), some (-5), some (20), some (-30), some (-5), some (20), some (-30), some (-5)]
def certR13 : Array Score := #[some (20), some (-5), some (20), some (20), some (20), some (20), some (20), some (20), some (20), some (-5), some (20), some (20), some (-30), some (-5), some (20), some (20), some (-30), some (-5), some (20), some (-30), some (-5), some (20), some (-30), some (-5)]
def certR14 : Array Score := #[some (20), some (20), some (20), some (20), some (20), some (-30), some (-5), some (20), some (20), some (-30), some (-5), some (20), some (-5), some (20), some (20), some (20), some (-5), some (20), some (20), some (-30), some (-5), some (20), some (-30), some (-5)]
def certR15 : Array Score := #[some (20), some (20), some (20), some (20), some (20), some (-5), some (-5), some (20), some (20), some (-5), some (-5), some (20), some (-5), some (-5), some (20), some (20), some (-5), some (-5), some (20), some (-5), some (-5), some (20), some (-5), some (-5)]
def certR16 : Array Score := #[some (20), some (20), some (20), some (20), some (20), some (-5), some (20), some (20), some (20), some (-5), some (20), some (20), some (-30), some (-5), some (20), some (20), some (-30), some (-5), some (20), some (-30), some (-5), some (20), some (-30), some (-5)]
def certR17 : Array Score := #[some (21), some (-29), some (-4), some (21), some (21), some (-4), some (21), some (21), some (21), none, some (-29), some (-4), some (21), some (21), some (21), some (21), some (-29), some (-4), some (21), some (-4), some (21), some (21), none, some (-29)]
def certR18 : Array Score := #[some (21), some (-29), some (-4), some (21), some (21), some (21), some (21), some (21), some (21), some (-29), some (-4), some (21), some (-4), some (21), some (21), some (21), none, some (-29), some (-4), some (-4), some (21), some (21), none, some (-29)]
def certR19 : Array Score := #[some (21), some (-4), some (-4), some (-4), some (21), some (-4), some (-4), some (-4), some (21), some (-4), some (-4), some (-4), some (21), some (21), some (21), some (21), some (-4), some (-4), some (-4), some (-4), some (-4), some (-4), some (-4), some (-4)]
def certR20 : Array Score := #[some (21), some (-4), some (-4), some (-4), some (21), some (21), some (21), some (21), some (21), some (-4), some (-4), some (-4), some (-4), some (-4), some (-4), some (21), some (-4), some (-4), some (-4), some (-4), some (-4), some (-4), some (-4), some (-4)]
def certR21 : Array Score := #[some (21), some (-4), some (21), some (21), some (21), some (-29), some (-4), some (21), some (21), none, some (-29), some (-4), some (21), some (21), some (21), some (21), some (-4), some (21), some (21), some (-29), some (-4), some (21), none, some (-29)]
def certR22 : Array Score := #[some (21), some (-4), some (21), some (21), some (21), some (21), some (21), some (21), some (21), some (-4), some (21), some (21), some (-29), some (-4), some (21), some (21), none, some (-29), some (-4), some (-29), some (-4), some (21), none, some (-29)]
def certR23 : Array Score := #[some (21), some (21), some (21), some (21), some (21), some (-29), some (-4), some (21), some (21), some (-29), some (-4), some (21), some (-4), some (21), some (21), some (21), some (-4), some (21), some (21), none, some (-29), some (-4), none, some (-29)]
def certR24 : Array Score := #[some (21), some (21), some (21), some (21), some (21), some (-4), some (-4), some (-4), some (21), some (-4), some (-4), some (-4), some (-4), some (-4), some (-4), some (21), some (-4), some (-4), some (-4), some (-4), some (-4), some (-4), some (-4), some (-4)]
def certR25 : Array Score := #[some (21), some (21), some (21), some (21), some (21), some (-4), some (21), some (21), some (21), some (-4), some (21), some (21), some (-29), some (-4), some (21), some (21), some (-29), some (-4), some (21), none, some (-29), some (-4), none, some (-29)]
def certR26 : Array Score := #[some (22), none, some (-28), some (-3), some (22), some (-3), some (22), some (22), some (22), none, none, some (-28), some (22), some (22), some (22), some (22), none, some (-28), some (-3), some (-3), some (22), some (22), none, none]
def certR27 : Array Score := #[some (22), none, some (-28), some (-3), some (22), some (22), some (22), some (22), some (22), none, some (-28), some (-3), some (-3), some (22), some (22), some (22), none, none, some (-28), some (-3), some (22), some (22), none, none]
def certR28 : Array Score := #[some (22), some (-28), some (-3), some (22), some (22), some (-28), some (-3), some (22), some (22), none, none, some (-28), some (22), some (22), some (22), some (22), some (-28), some (-3), some (22), some (-28), some (-3), some (22), none, none]
def certR29 : Array Score := #[some (22), some (-28), some (-3), some (22), some (22), some (22), some (22), some (22), some (22), some (-28), some (-3), some (22), some (-28), some (-3), some (22), some (22), none, none, some (-28), some (-28), some (-3), some (22), none, none]
def certR30 : Array Score := #[some (22), some (-3), some (22), some (22), some (22), none, some (-28), some (-3), some (22), none, none, some (-28), some (22), some (22), some (22), some (22), some (-3), some (22), some (22), none, some (-28), some (-3), none, none]
def certR31 : Array Score := #[some (22), some (-3), some (22), some (22), some (22), some (22), some (22), some (22), some (22), some (-3), some (22), some (22), none, some (-28), some (-3), some (22), none, none, some (-28), none, some (-28), some (-3), none, none]
def certR32 : Array Score := #[some (22), some (22), some (22), some (22), some (22), none, some (-28), some (-3), some (22), none, some (-28), some (-3), some (-3), some (22), some (22), some (22), some (-3), some (22), some (22), none, none, some (-28), none, none]
def certR33 : Array Score := #[some (22), some (22), some (22), some (22), some (22), some (-28), some (-3), some (22), some (22), some (-28), some (-3), some (22), some (-28), some (-3), some (22), some (22), some (-28), some (-3), some (22), none, none, some (-28), none, none]
def certR34 : Array Score := #[some (22), some (22), some (22), some (22), some (22), some (-3), some (22), some (22), some (22), some (-3), some (22), some (22), none, some (-28), some (-3), some (22), none, some (-28), some (-3), none, none, some (-28), none, none]
def certR35 : Array Score := #[some (24), some (-26), some (-1), some (24), some (24), some (-26), some (-1), some (24), some (24), some (-26), some (-1), some (24), some (-26), some (-1), some (24), some (24), some (-26), some (-1), some (24), some (-26), some (-1), some (24), some (-26), some (-1)]
def certR36 : Array Score := #[some (24), some (-1), some (-1), some (24), some (24), some (-1), some (24), some (24), some (24), some (-26), some (-1), some (-1), some (-1), some (24), some (24), some (24), some (-26), some (-1), some (-1), some (-1), some (24), some (24), some (-26), some (-1)]
def certR37 : Array Score := #[some (24), some (-1), some (24), some (24), some (24), some (-1), some (-1), some (24), some (24), some (-26), some (-1), some (-1), some (-1), some (24), some (24), some (24), some (-1), some (24), some (24), some (-26), some (-1), some (-1), some (-26), some (-1)]
def certR38 : Array Score := #[some (24), some (-1), some (24), some (24), some (24), some (-1), some (24), some (24), some (24), some (-1), some (24), some (24), some (-1), some (-1), some (24), some (24), some (-26), some (-1), some (-1), some (-26), some (-1), some (-1), some (-26), some (-1)]
def certR39 : Array Score := #[some (25), some (-25), some (0), some (0), some (25), some (0), some (0), some (25), some (25), some (-25), some (0), some (0), some (25), some (25), some (25), some (25), some (-25), some (0), some (0), some (0), some (0), some (25), some (-25), some (0)]
def certR40 : Array Score := #[some (25), some (-25), some (0), some (0), some (25), some (25), some (25), some (25), some (25), some (-25), some (0), some (0), some (0), some (0), some (25), some (25), some (-25), some (0), some (0), some (0), some (0), some (25), some (-25), some (0)]
def certR41 : Array Score := #[some (25), some (0), some (0), some (25), some (25), some (-25), some (0), some (0), some (25), some (-25), some (0), some (0), some (25), some (25), some (25), some (25), some (0), some (0), some (25), some (-25), some (0), some (0), some (-25), some (0)]
def certR42 : Array Score := #[some (25), some (0), some (0), some (25), some (25), some (25), some (25), some (25), some (25), some (0), some (0), some (25), some (-25), some (0), some (0), some (25), some (-25), some (0), some (0), some (-25), some (0), some (0), some (-25), some (0)]
def certR43 : Array Score := #[some (25), some (25), some (25), some (25), some (25), some (-25), some (0), some (0), some (25), some (-25), some (0), some (0), some (0), some (0), some (25), some (25), some (0), some (0), some (25), some (-25), some (0), some (0), some (-25), some (0)]
def certR44 : Array Score := #[some (25), some (25), some (25), some (25), some (25), some (0), some (0), some (25), some (25), some (0), some (0), some (25), some (-25), some (0), some (0), some (25), some (-25), some (0), some (0), some (-25), some (0), some (0), some (-25), some (0)]
def certR45 : Array Score := #[some (26), some (-24), some (1), some (26), some (26), some (1), some (26), some (26), some (26), none, some (-24), some (1), some (1), some (26), some (26), some (26), some (-24), some (1), some (26), some (-24), some (1), some (26), none, some (-24)]
def certR46 : Array Score := #[some (26), some (-24), some (1), some (26), some (26), some (1), some (26), some (26), some (26), some (-24), some (1), some (26), some (1), some (26), some (26), some (26), none, some (-24), some (1), some (-24), some (1), some (26), none, some (-24)]
def certR47 : Array Score := #[some (26), some (1), some (26), some (26), some (26), some (-24), some (1), some (26), some (26), none, some (-24), some (1), some (1), some (26), some (26), some (26), some (-24), some (1), some (26), some (-24), some (1), some (26), none, some (-24)]
def certR48 : Array Score := #[some (26), some (1), some (26), some (26), some (26), some (-24), some (1), some (26), some (26), some (-24), some (1), some (26), some (1), some (26), some (26), some (26), some (-24), some (1), some (26), none, some (-24), some (1), none, some (-24)]
def certR49 : Array Score := #[some (26), some (1), some (26), some (26), some (26), some (1), some (26), some (26), some (26), some (-24), some (1), some (26), some (-24), some (1), some (26), some (26), none, some (-24), some (1), some (-24), some (1), some (26), none, some (-24)]
def certR50 : Array Score := #[some (26), some (1), some (26), some (26), some (26), some (1), some (26), some (26), some (26), some (-24), some (1), some (26), some (-24), some (1), some (26), some (26), some (-24), some (1), some (26), none, some (-24), some (1), none, some (-24)]
def certR51 : Array Score := #[some (27), some (-23), some (2), some (2), some (27), some (2), some (27), some (27), some (27), none, some (-23), some (2), some (2), some (27), some (27), some (27), some (-23), some (2), some (2), some (-23), some (2), some (27), none, some (-23)]
def certR52 : Array Score := #[some (27), some (-23), some (2), some (2), some (27), some (2), some (27), some (27), some (27), some (-23), some (2), some (2), some (2), some (27), some (27), some (27), none, some (-23), some (2), some (-23), some (2), some (27), none, some (-23)]
def certR53 : Array Score := #[some (27), some (-23), some (2), some (27), some (27), some (2), some (2), some (27), some (27), none, some (-23), some (2), some (2), some (27), some (27), some (27), some (-23), some (2), some (27), some (-23), some (2), some (2), none, some (-23)]
def certR54 : Array Score := #[some (27), some (-23), some (2), some (27), some (27), some (2), some (27), some (27), some (27), some (-23), some (2), some (27), some (2), some (2), some (27), some (27), none, some (-23), some (2), some (-23), some (2), some (2), none, some (-23)]
def certR55 : Array Score := #[some (27), some (2), some (2), some (27), some (27), some (-23), some (2), some (27), some (27), none, some (-23), some (2), some (2), some (27), some (27), some (27), some (-23), some (2), some (2), some (-23), some (2), some (27), none, some (-23)]
def certR56 : Array Score := #[some (27), some (2), some (2), some (27), some (27), some (2), some (27), some (27), some (27), some (-23), some (2), some (2), some (-23), some (2), some (27), some (27), none, some (-23), some (2), some (-23), some (2), some (27), none, some (-23)]
def certR57 : Array Score := #[some (27), some (2), some (27), some (27), some (27), some (-23), some (2), some (2), some (27), none, some (-23), some (2), some (2), some (27), some (27), some (27), some (-23), some (2), some (27), some (-23), some (2), some (2), none, some (-23)]
def certR58 : Array Score := #[some (27), some (2), some (27), some (27), some (27), some (-23), some (2), some (2), some (27), some (-23), some (2), some (2), some (2), some (27), some (27), some (27), some (-23), some (2), some (27), none, some (-23), some (2), none, some (-23)]
def certR59 : Array Score := #[some (27), some (2), some (27), some (27), some (27), some (-23), some (2), some (27), some (27), some (-23), some (2), some (27), some (2), some (2), some (27), some (27), some (-23), some (2), some (2), none, some (-23), some (2), none, some (-23)]
def certR60 : Array Score := #[some (27), some (2), some (27), some (27), some (27), some (2), some (2), some (27), some (27), some (-23), some (2), some (2), some (-23), some (2), some (27), some (27), some (-23), some (2), some (27), none, some (-23), some (2), none, some (-23)]
def certR61 : Array Score := #[some (27), some (2), some (27), some (27), some (27), some (2), some (27), some (27), some (27), some (-23), some (2), some (27), some (-23), some (2), some (2), some (27), none, some (-23), some (2), some (-23), some (2), some (2), none, some (-23)]
def certR62 : Array Score := #[some (27), some (2), some (27), some (27), some (27), some (2), some (27), some (27), some (27), some (-23), some (2), some (27), some (-23), some (2), some (2), some (27), some (-23), some (2), some (2), none, some (-23), some (2), none, some (-23)]
def certR63 : Array Score := #[some (28), some (-22), some (3), some (3), some (28), some (3), some (3), some (28), some (28), some (-22), some (3), some (3), some (3), some (28), some (28), some (28), some (-22), some (3), some (3), some (-22), some (3), some (3), some (-22), some (3)]
def certR64 : Array Score := #[some (28), some (-22), some (3), some (3), some (28), some (3), some (28), some (28), some (28), some (-22), some (3), some (3), some (3), some (3), some (28), some (28), some (-22), some (3), some (3), some (-22), some (3), some (3), some (-22), some (3)]
def certR65 : Array Score := #[some (28), some (3), some (3), some (28), some (28), some (-22), some (3), some (3), some (28), some (-22), some (3), some (3), some (3), some (28), some (28), some (28), some (-22), some (3), some (3), some (-22), some (3), some (3), some (-22), some (3)]
def certR66 : Array Score := #[some (28), some (3), some (3), some (28), some (28), some (3), some (28), some (28), some (28), some (-22), some (3), some (3), some (-22), some (3), some (3), some (28), some (-22), some (3), some (3), some (-22), some (3), some (3), some (-22), some (3)]
def certR67 : Array Score := #[some (28), some (3), some (28), some (28), some (28), some (-22), some (3), some (3), some (28), some (-22), some (3), some (3), some (3), some (3), some (28), some (28), some (-22), some (3), some (3), some (-22), some (3), some (3), some (-22), some (3)]
def certR68 : Array Score := #[some (28), some (3), some (28), some (28), some (28), some (3), some (3), some (28), some (28), some (-22), some (3), some (3), some (-22), some (3), some (3), some (28), some (-22), some (3), some (3), some (-22), some (3), some (3), some (-22), some (3)]
def certR69 : Array Score := #[some (29), none, some (-21), some (4), some (4), some (29), some (29), some (29), some (29), none, some (-21), some (4), some (29), some (29), some (29), some (29), none, some (-21), some (4), some (29), some (29), some (29), none, some (-21)]
def certR70 : Array Score := #[some (29), none, some (-21), some (4), some (29), some (4), some (29), some (29), some (29), none, some (-21), some (4), some (4), some (29), some (29), some (29), none, some (-21), some (4), some (-21), some (4), some (29), none, some (-21)]
def certR71 : Array Score := #[some (29), some (-21), some (4), some (4), some (29), some (4), some (4), some (29), some (29), some (-21), some (4), some (4), some (4), some (4), some (29), some (29), some (-21), some (4), some (4), some (4), some (4), some (29), some (-21), some (4)]
def certR72 : Array Score := #[some (29), some (-21), some (4), some (29), some (29), some (-21), some (4), some (29), some (29), none, some (-21), some (4), some (4), some (29), some (29), some (29), none, some (-21), some (4), some (-21), some (4), some (29), none, some (-21)]
def certR73 : Array Score := #[some (29), some (-21), some (4), some (29), some (29), some (-21), some (4), some (29), some (29), none, some (-21), some (4), some (4), some (29), some (29), some (29), some (-21), some (4), some (29), none, some (-21), some (4), none, some (-21)]
def certR74 : Array Score := #[some (29), some (-21), some (4), some (29), some (29), some (4), some (29), some (29), some (29), none, some (-21), some (4), some (-21), some (4), some (29), some (29), none, some (-21), some (4), some (-21), some (4), some (29), none, some (-21)]
def certR75 : Array Score := #[some (29), some (-21), some (4), some (29), some (29), some (4), some (29), some (29), some (29), some (-21), some (4), some (29), some (-21), some (4), some (29), some (29), none, some (-21), some (4), none, some (-21), some (4), none, some (-21)]
def certR76 : Array Score := #[some (29), some (4), some (4), some (4), some (29), some (4), some (4), some (4), some (29), some (-21), some (4), some (4), some (29), some (29), some (29), some (29), some (4), some (4), some (4), some (4), some (4), some (4), some (-21), some (4)]
def certR77 : Array Score := #[some (29), some (4), some (4), some (4), some (29), some (29), some (29), some (29), some (29), some (4), some (4), some (4), some (4), some (4), some (4), some (29), some (-21), some (4), some (4), some (4), some (4), some (4), some (-21), some (4)]
def certR78 : Array Score := #[some (29), some (4), some (4), some (29), some (29), some (-21), some (4), some (4), some (29), some (-21), some (4), some (4), some (4), some (4), some (29), some (29), some (4), some (4), some (29), some (-21), some (4), some (4), some (-21), some (4)]
def certR79 : Array Score := #[some (29), some (4), some (4), some (29), some (29), some (4), some (4), some (29), some (29), some (4), some (4), some (29), some (-21), some (4), some (4), some (29), some (-21), some (4), some (4), some (-21), some (4), some (4), some (-21), some (4)]
def certR80 : Array Score := #[some (29), some (4), some (29), some (29), some (29), none, some (-21), some (4), some (29), none, some (-21), some (4), some (4), some (29), some (29), some (29), some (-21), some (4), some (29), none, some (-21), some (4), none, some (-21)]
def certR81 : Array Score := #[some (29), some (4), some (29), some (29), some (29), some (-21), some (4), some (29), some (29), none, some (-21), some (4), some (-21), some (4), some (29), some (29), some (-21), some (4), some (29), none, some (-21), some (4), none, some (-21)]
def certR82 : Array Score := #[some (29), some (4), some (29), some (29), some (29), some (-21), some (4), some (29), some (29), some (-21), some (4), some (29), some (-21), some (4), some (29), some (29), none, some (-21), some (4), none, some (-21), some (4), none, some (-21)]
def certR83 : Array Score := #[some (29), some (4), some (29), some (29), some (29), some (4), some (29), some (29), some (29), some (-21), some (4), some (29), none, some (-21), some (4), some (29), none, some (-21), some (4), none, some (-21), some (4), none, some (-21)]
def certR84 : Array Score := #[some (29), some (29), some (29), some (29), some (29), none, some (-21), some (4), some (4), none, some (-21), some (4), some (29), some (29), some (29), some (29), some (29), some (29), some (29), none, some (-21), some (4), none, some (-21)]
def certR85 : Array Score := #[some (29), some (29), some (29), some (29), some (29), some (4), some (4), some (4), some (29), some (4), some (4), some (4), some (4), some (4), some (4), some (29), some (4), some (4), some (4), some (-21), some (4), some (4), some (-21), some (4)]
def certR86 : Array Score := #[some (29), some (29), some (29), some (29), some (29), some (29), some (29), some (29), some (29), some (29), some (29), some (29), none, some (-21), some (4), some (4), none, some (-21), some (4), none, some (-21), some (4), none, some (-21)]
def certR87 : Array Score := #[some (30), none, none, some (-20), some (5), some (5), some (30), some (30), some (30), none, none, some (-20), some (5), some (30), some (30), some (30), none, none, some (-20), some (-20), some (5), some (30), none, none]
def certR88 : Array Score := #[some (30), none, some (-20), some (5), some (30), some (-20), some (5), some (30), some (30), none, none, some (-20), some (5), some (30), some (30), some (30), none, none, some (-20), some (-20), some (5), some (30), none, none]
def certR89 : Array Score := #[some (30), none, some (-20), some (5), some (30), some (5), some (30), some (30), some (30), none, none, some (-20), some (-20), some (5), some (30), some (30), none, none, some (-20), some (-20), some (5), some (30), none, none]
def certR90 : Array Score := #[some (30), some (-20), some (5), some (30), some (30), none, some (-20), some (5), some (30), none, none, some (-20), some (5), some (30), some (30), some (30), some (-20), some (5), some (30), none, none, some (-20), none, none]
def certR91 : Array Score := #[some (30), some (-20), some (5), some (30), some (30), some (5), some (30), some (30), some (30), some (-20), some (5), some (30), none, some (-20), some (5), some (30), none, none, some (-20), none, none, some (-20), none, none]
def certR92 : Array Score := #[some (30), some (5), some (30), some (30), some (30), none, none, some (-20), some (5), none, none, some (-20), some (5), some (30), some (30), some (30), some (-20), some (5), some (30), none, none, some (-20), none, none]
def certR93 : Array Score := #[some (30), some (5), some (30), some (30), some (30), none, some (-20), some (5), some (30), none, none, some (-20), some (-20), some (5), some (30), some (30), some (-20), some (5), some (30), none, none, some (-20), none, none]
def certR94 : Array Score := #[some (30), some (5), some (30), some (30), some (30), some (-20), some (5), some (30), some (30), some (-20), some (5), some (30), none, some (-20), some (5), some (30), none, none, some (-20), none, none, some (-20), none, none]
def certR95 : Array Score := #[some (30), some (5), some (30), some (30), some (30), some (5), some (30), some (30), some (30), some (-20), some (5), some (30), none, none, some (-20), some (5), none, none, some (-20), none, none, some (-20), none, none]
def certR96 : Array Score := #[some (31), none, some (-19), some (6), some (31), some (-19), some (6), some (6), some (31), none, some (-19), some (6), some (6), some (31), some (31), some (31), none, some (-19), some (6), none, some (-19), some (6), none, some (-19)]
def certR97 : Array Score := #[some (31), none, some (-19), some (6), some (31), some (6), some (31), some (31), some (31), none, some (-19), some (6), some (-19), some (6), some (6), some (31), none, some (-19), some (6), none, some (-19), some (6), none, some (-19)]
def certR98 : Array Score := #[some (31), some (-19), some (6), some (6), some (31), none, some (-19), some (6), some (31), none, some (-19), some (6), some (6), some (31), some (31), some (31), none, some (-19), some (6), none, some (-19), some (6), none, some (-19)]
def certR99 : Array Score := #[some (31), some (-19), some (6), some (6), some (31), some (6), some (31), some (31), some (31), none, some (-19), some (6), none, some (-19), some (6), some (31), none, some (-19), some (6), none, some (-19), some (6), none, some (-19)]
def certR100 : Array Score := #[some (31), some (-19), some (6), some (31), some (31), some (-19), some (6), some (31), some (31), none, some (-19), some (6), some (-19), some (6), some (31), some (31), none, some (-19), some (6), none, some (-19), some (6), none, some (-19)]
def certR101 : Array Score := #[some (31), some (6), some (31), some (31), some (31), none, some (-19), some (6), some (31), none, some (-19), some (6), some (-19), some (6), some (6), some (31), none, some (-19), some (6), none, some (-19), some (6), none, some (-19)]
def certR102 : Array Score := #[some (31), some (6), some (31), some (31), some (31), some (-19), some (6), some (6), some (31), none, some (-19), some (6), none, some (-19), some (6), some (31), none, some (-19), some (6), none, some (-19), some (6), none, some (-19)]
def certR103 : Array Score := #[some (32), none, some (-18), some (7), some (32), some (7), some (7), some (32), some (32), none, some (-18), some (7), some (7), some (7), some (32), some (32), none, some (-18), some (7), some (7), some (7), some (32), none, some (-18)]
def certR104 : Array Score := #[some (32), some (-18), some (-18), some (7), some (32), some (-18), some (7), some (32), some (32), none, some (-18), some (7), some (7), some (7), some (32), some (32), some (-18), some (-18), some (7), some (-18), some (7), some (32), none, some (-18)]
def certR105 : Array Score := #[some (32), some (-18), some (-18), some (7), some (32), some (7), some (7), some (32), some (32), some (-18), some (-18), some (7), some (-18), some (7), some (32), some (32), none, some (-18), some (7), some (-18), some (7), some (32), none, some (-18)]
def certR106 : Array Score := #[some (32), some (-18), some (7), some (7), some (32), some (-18), some (7), some (7), some (32), some (-18), some (7), some (7), some (7), some (7), some (7), some (32), some (-18), some (7), some (7), some (-18), some (7), some (7), some (-18), some (7)]
def certR107 : Array Score := #[some (32), some (-18), some (7), some (7), some (32), some (-18), some (7), some (32), some (32), none, some (-18), some (7), some (-18), some (7), some (32), some (32), none, some (-18), some (7), some (-18), some (7), some (32), none, some (-18)]
def certR108 : Array Score := #[some (32), some (-18), some (7), some (7), some (32), some (7), some (7), some (7), some (32), some (-18), some (7), some (7), some (-18), some (7), some (7), some (32), some (-18), some (7), some (7), some (-18), some (7), some (7), some (-18), some (7)]
def certR109 : Array Score := #[some (32), some (-18), some (7), some (32), some (32), some (-18), some (-18), some (7), some (32), none, some (-18), some (7), some (7), some (7), some (32), some (32), some (-18), some (7), some (32), some (-18), some (-18), some (7), none, some (-18)]
def certR110 : Array Score := #[some (32), some (-18), some (7), some (32), some (32), some (-18), some (7), some (7), some (32), none, some (-18), some (7), some (-18), some (7), some (32), some (32), some (-18), some (7), some (32), none, some (-18), some (7), none, some (-18)]
def certR111 : Array Score := #[some (32), some (-18), some (7), some (32), some (32), some (-18), some (7), some (32), some (32), some (-18), some (7), some (32), some (-18), some (7), some (7), some (32), none, some (-18), some (7), none, some (-18), some (7), none, some (-18)]
def certR112 : Array Score := #[some (32), some (-18), some (7), some (32), some (32), some (7), some (7), some (32), some (32), some (-18), some (7), some (32), some (-18), some (-18), some (7), some (32), none, some (-18), some (7), some (-18), some (-18), some (7), none, some (-18)]
def certR113 : Array Score := #[some (32), some (7), some (7), some (7), some (32), some (-18), some (7), some (7), some (32), some (-18), some (7), some (7), some (-18), some (7), some (7), some (32), some (-18), some (7), some (7), some (-18), some (7), some (7), some (-18), some (7)]
def certR114 : Array Score := #[some (32), some (7), some (7), some (32), some (32), none, some (-18), some (7), some (32), none, some (-18), some (7), some (7), some (7), some (32), some (32), some (7), some (7), some (32), none, some (-18), some (7), none, some (-18)]
def certR115 : Array Score := #[some (32), some (7), some (7), some (32), some (32), some (-18), some (-18), some (7), some (32), some (-18), some (-18), some (7), some (-18), some (7), some (32), some (32), some (-18), some (7), some (32), none, some (-18), some (7), none, some (-18)]
def certR116 : Array Score := #[some (32), some (7), some (7), some (32), some (32), some (-18), some (7), some (32), some (32), some (-18), some (7), some (32), some (-18), some (-18), some (7), some (32), some (-18), some (-18), some (7), none, some (-18), some (7), none, some (-18)]
def certR117 : Array Score := #[some (32), some (7), some (7), some (32), some (32), some (7), some (7), some (32), some (32), some (7), some (7), some (32), none, some (-18), some (7), some (32), none, some (-18), some (7), none, some (-18), some (7), none, some (-18)]
def certR118 : Array Score := #[some (33), none, none, some (-17), some (8), some (-17), some (8), some (33), some (33), none, none, some (-17), some (33), some (33), some (33), some (33), none, none, some (-17), some (-17), some (8), some (33), none, none]
def certR119 : Array Score := #[some (33), none, none, some (-17), some (8), some (8), some (8), some (33), some (33), none, none, some (-17), some (8), some (33), some (33), some (33), none, none, some (-17), some (-17), some (8), some (33), none, none]
def certR120 : Array Score := #[some (33), none, none, some (-17), some (8), some (8), some (33), some (33), some (33), none, none, none, some (8), some (33), some (33), some (33), none, none, some (-17), some (-17), some (8), some (33), none, none]
def certR121 : Array Score := #[some (33), none, none, some (-17), some (8), some (8), some (33), some (33), some (33), none, none, some (-17), some (8), some (8), some (33), some (33), none, none, some (-17), some (-17), some (8), some (33), none, none]
def certR122 : Array Score := #[some (33), none, none, some (-17), some (8), some (8), some (33), some (33), some (33), none, none, some (-17), some (8), some (33), some (33), some (33), none, none, none, some (-17), some (8), some (33), none, none]
def certR123 : Array Score := #[some (33), none, none, some (-17), some (8), some (33), some (33), some (33), some (33), none, none, some (-17), some (-17), some (8), some (33), some (33), none, none, some (-17), some (-17), some (8), some (33), none, none]
def certR124 : Array Score := #[some (33), none, some (-17), some (8), some (8), some (-17), some (8), some (33), some (33), none, none, some (-17), some (8), some (33), some (33), some (33), none, none, some (-17), some (-17), some (8), some (33), none, none]
def certR125 : Array Score := #[some (33), none, some (-17), some (8), some (8), some (8), some (8), some (33), some (33), none, some (-17), some (8), some (8), some (8), some (33), some (33), none, some (-17), some (8), some (8), some (8), some (33), none, some (-17)]
def certR126 : Array Score := #[some (33), none, some (-17), some (8), some (8), some (8), some (33), some (33), some (33), none, none, some (-17), some (-17), some (8), some (33), some (33), none, none, some (-17), some (-17), some (8), some (33), none, none]
def certR127 : Array Score := #[some (33), none, some (-17), some (8), some (33), some (-17), some (8), some (33), some (33), none, none, none, some (8), some (33), some (33), some (33), none, none, some (-17), some (-17), some (8), some (33), none, none]
def certR128 : Array Score := #[some (33), none, some (-17), some (8), some (33), some (8), some (33), some (33), some (33), none, none, some (-17), some (-17), some (8), some (33), some (33), none, none, none, some (-17), some (8), some (33), none, none]
def certR129 : Array Score := #[some (33), some (-17), some (8), some (8), some (8), some (-17), some (8), some (8), some (8), some (-17), some (8), some (8), some (8), some (33), some (33), some (33), some (-17), some (8), some (8), some (-17), some (8), some (8), some (-17), some (8)]
def certR130 : Array Score := #[some (33), some (-17), some (8), some (8), some (8), some (8), some (8), some (8), some (8), some (-17), some (8), some (8), some (8), some (8), some (8), some (8), some (-17), some (8), some (8), some (8), some (8), some (8), some (-17), some (8)]
def certR131 : Array Score := #[some (33), some (-17), some (8), some (8), some (8), some (8), some (33), some (33), some (33), some (-17), some (8), some (8), some (-17), some (8), some (8), some (8), some (-17), some (8), some (8), some (-17), some (8), some (8), some (-17), some (8)]
def certR132 : Array Score := #[some (33), some (-17), some (8), some (33), some (33), none, none, some (-17), some (8), none, none, some (-17), some (33), some (33), some (33), some (33), some (-17), some (8), some (33), none, none, some (-17), none, none]
def certR133 : Array Score := #[some (33), some (-17), some (8), some (33), some (33), none, some (-17), some (8), some (8), none, none, some (-17), some (8), some (33), some (33), some (33), some (-17), some (8), some (33), none, none, some (-17), none, none]
def certR134 : Array Score := #[some (33), some (-17), some (8), some (33), some (33), none, some (-17), some (8), some (33), none, none, none, some (8), some (33), some (33), some (33), some (-17), some (8), some (33), none, none, some (-17), none, none]
def certR135 : Array Score := #[some (33), some (-17), some (8), some (33), some (33), some (-17), some (8), some (33), some (33), none, none, some (-17), some (-17), some (8), some (33), some (33), none, none, some (-17), some (-17), some (8), some (33), none, none]
def certR136 : Array Score := #[some (33), some (-17), some (8), some (33), some (33), some (-17), some (8), some (33), some (33), none, none, some (-17), some (-17), some (8), some (33), some (33), some (-17), some (8), some (33), none, none, some (-17), none, none]
def certR137 : Array Score := #[some (33), some (-17), some (8), some (33), some (33), some (-17), some (8), some (33), some (33), some (-17), some (8), some (33), some (-17), some (8), some (33), some (33), none, none, some (-17), none, none, some (-17), none, none]
def certR138 : Array Score := #[some (33), some (-17), some (8), some (33), some (33), some (8), some (33), some (33), some (33), some (-17), some (8), some (33), none, some (-17), some (8), some (8), none, none, some (-17), none, none, some (-17), none, none]
def certR139 : Array Score := #[some (33), some (-17), some (8), some (33), some (33), some (8), some (33), some (33), some (33), some (-17), some (8), some (33), none, some (-17), some (8), some (33), none, none, none, none, none, some (-17), none, none]
def certR140 : Array Score := #[some (33), some (-17), some (8), some (33), some (33), some (33), some (33), some (33), some (33), some (-17), some (8), some (33), none, none, some (-17), some (8), none, none, some (-17), none, none, some (-17), none, none]
def certR141 : Array Score := #[some (33), some (8), some (8), some (8), some (8), some (-17), some (8), some (8), some (8), some (-17), some (8), some (8), some (8), some (8), some (8), some (8), some (8), some (8), some (8), some (-17), some (8), some (8), some (-17), some (8)]
def certR142 : Array Score := #[some (33), some (8), some (8), some (8), some (8), some (8), some (8), some (8), some (8), some (8), some (8), some (8), some (-17), some (8), some (8), some (8), some (-17), some (8), some (8), some (-17), some (8), some (8), some (-17), some (8)]
def certR143 : Array Score := #[some (33), some (8), some (8), some (33), some (33), none, none, some (-17), some (8), none, none, some (-17), some (8), some (33), some (33), some (33), some (-17), some (8), some (33), none, none, some (-17), none, none]
def certR144 : Array Score := #[some (33), some (8), some (8), some (33), some (33), none, some (-17), some (8), some (8), none, some (-17), some (8), some (8), some (8), some (33), some (33), some (8), some (8), some (33), none, some (-17), some (8), none, some (-17)]
def certR145 : Array Score := #[some (33), some (8), some (8), some (33), some (33), some (8), some (8), some (33), some (33), some (8), some (8), some (33), none, some (-17), some (8), some (8), none, some (-17), some (8), none, some (-17), some (8), none, some (-17)]
def certR146 : Array Score := #[some (33), some (8), some (8), some (33), some (33), some (8), some (33), some (33), some (33), some (-17), some (8), some (33), none, none, some (-17), some (8), none, none, some (-17), none, none, some (-17), none, none]
def certR147 : Array Score := #[some (33), some (8), some (33), some (33), some (33), none, none, some (-17), some (8), none, none, none, some (8), some (33), some (33), some (33), some (-17), some (8), some (33), none, none, some (-17), none, none]
def certR148 : Array Score := #[some (33), some (8), some (33), some (33), some (33), none, none, some (-17), some (8), none, none, some (-17), some (8), some (8), some (33), some (33), some (-17), some (8), some (33), none, none, some (-17), none, none]
def certR149 : Array Score := #[some (33), some (8), some (33), some (33), some (33), none, none, some (-17), some (8), none, none, some (-17), some (8), some (33), some (33), some (33), some (-17), some (8), some (33), none, none, none, none, none]
def certR150 : Array Score := #[some (33), some (8), some (33), some (33), some (33), none, some (-17), some (8), some (8), none, none, some (-17), some (-17), some (8), some (33), some (33), some (-17), some (8), some (33), none, none, some (-17), none, none]
def certR151 : Array Score := #[some (33), some (8), some (33), some (33), some (33), none, some (-17), some (8), some (33), none, none, some (-17), some (-17), some (8), some (33), some (33), some (-17), some (8), some (33), none, none, none, none, none]
def certR152 : Array Score := #[some (33), some (8), some (33), some (33), some (33), some (-17), some (8), some (8), some (8), some (-17), some (8), some (8), some (-17), some (8), some (8), some (8), some (-17), some (8), some (8), some (-17), some (8), some (8), some (-17), some (8)]
def certR153 : Array Score := #[some (33), some (8), some (33), some (33), some (33), some (-17), some (8), some (33), some (33), some (-17), some (8), some (33), none, some (-17), some (8), some (8), none, none, some (-17), none, none, some (-17), none, none]
def certR154 : Array Score := #[some (33), some (8), some (33), some (33), some (33), some (-17), some (8), some (33), some (33), some (-17), some (8), some (33), none, some (-17), some (8), some (33), none, none, some (-17), none, none, none, none, none]
def certR155 : Array Score := #[some (33), some (8), some (33), some (33), some (33), some (8), some (8), some (33), some (33), some (-17), some (8), some (33), none, none, some (-17), some (8), none, none, some (-17), none, none, some (-17), none, none]
def certR156 : Array Score := #[some (33), some (8), some (33), some (33), some (33), some (8), some (33), some (33), some (33), some (-17), some (8), some (33), none, none, some (-17), some (8), none, none, none, none, none, some (-17), none, none]
def certR157 : Array Score := #[some (33), some (8), some (33), some (33), some (33), some (8), some (33), some (33), some (33), some (-17), some (8), some (33), none, none, some (-17), some (8), none, none, some (-17), none, none, none, none, none]
def certR158 : Array Score := #[some (33), some (33), some (33), some (33), some (33), none, none, some (-17), some (8), none, none, some (-17), some (-17), some (8), some (33), some (33), some (-17), some (8), some (33), none, none, some (-17), none, none]
def certR159 : Array Score := #[some (33), some (33), some (33), some (33), some (33), some (-17), some (8), some (33), some (33), some (-17), some (8), some (33), none, none, some (-17), some (8), none, none, some (-17), none, none, some (-17), none, none]
def certR160 : Array Score := #[some (34), none, none, none, some (-16), some (9), some (34), some (34), some (34), none, none, none, some (9), some (34), some (34), some (34), none, none, none, some (-16), some (9), some (34), none, none]
def certR161 : Array Score := #[some (34), none, none, some (-16), some (9), some (-16), some (9), some (34), some (34), none, none, none, some (9), some (34), some (34), some (34), none, none, none, some (-16), some (9), some (34), none, none]
def certR162 : Array Score := #[some (34), none, none, some (-16), some (9), some (-16), some (9), some (34), some (34), none, none, none, some (9), some (34), some (34), some (34), none, none, some (-16), none, some (-16), some (9), none, none]
def certR163 : Array Score := #[some (34), none, none, some (-16), some (9), some (9), some (9), some (34), some (34), none, none, some (-16), some (9), some (9), some (34), some (34), none, none, some (-16), some (9), some (9), some (34), none, none]
def certR164 : Array Score := #[some (34), none, none, some (-16), some (9), some (9), some (34), some (34), some (34), none, none, none, some (-16), some (9), some (34), some (34), none, none, none, some (-16), some (9), some (34), none, none]
def certR165 : Array Score := #[some (34), none, none, some (-16), some (9), some (9), some (34), some (34), some (34), none, none, some (-16), some (-16), some (9), some (34), some (34), none, none, none, none, some (-16), some (9), none, none]
def certR166 : Array Score := #[some (34), none, some (-16), some (9), some (9), some (9), some (9), some (9), some (34), none, some (-16), some (9), some (9), some (9), some (9), some (34), none, some (-16), some (9), some (9), some (9), some (9), none, some (-16)]
def certR167 : Array Score := #[some (34), none, some (-16), some (9), some (34), none, some (-16), some (9), some (34), none, none, none, some (9), some (34), some (34), some (34), none, none, some (-16), none, some (-16), some (9), none, none]
def certR168 : Array Score := #[some (34), none, some (-16), some (9), some (34), none, some (-16), some (9), some (34), none, none, none, some (9), some (34), some (34), some (34), none, some (-16), some (9), none, none, some (-16), none, none]
def certR169 : Array Score := #[some (34), none, some (-16), some (9), some (34), some (9), some (34), some (34), some (34), none, none, some (-16), none, some (-16), some (9), some (34), none, none, none, none, some (-16), some (9), none, none]
def certR170 : Array Score := #[some (34), none, some (-16), some (9), some (34), some (9), some (34), some (34), some (34), none, some (-16), some (9), none, some (-16), some (9), some (34), none, none, none, none, none, some (-16), none, none]
def certR171 : Array Score := #[some (34), some (-16), some (9), some (34), some (34), none, none, some (-16), some (9), none, none, none, some (9), some (34), some (34), some (34), none, some (-16), some (9), none, none, some (-16), none, none]
def certR172 : Array Score := #[some (34), some (-16), some (9), some (34), some (34), none, none, some (-16), some (9), none, none, none, some (9), some (34), some (34), some (34), some (-16), some (9), some (34), none, none, none, none, none]
def certR173 : Array Score := #[some (34), some (-16), some (9), some (34), some (34), some (9), some (34), some (34), some (34), none, some (-16), some (9), none, none, some (-16), some (9), none, none, none, none, none, some (-16), none, none]
def certR174 : Array Score := #[some (34), some (-16), some (9), some (34), some (34), some (9), some (34), some (34), some (34), some (-16), some (9), some (34), none, none, some (-16), some (9), none, none, none, none, none, none, none, none]
def certR175 : Array Score := #[some (34), some (9), some (9), some (9), some (34), none, some (-16), some (9), some (9), none, some (-16), some (9), some (9), some (9), some (9), some (34), some (9), some (9), some (9), none, some (-16), some (9), none, some (-16)]
def certR176 : Array Score := #[some (34), some (9), some (9), some (9), some (34), some (9), some (9), some (9), some (34), some (9), some (9), some (9), none, some (-16), some (9), some (9), none, some (-16), some (9), none, some (-16), some (9), none, some (-16)]
def certR177 : Array Score := #[some (34), some (9), some (9), some (34), some (34), none, none, some (-16), some (9), none, none, some (-16), some (9), some (9), some (34), some (34), some (9), some (9), some (34), none, none, some (-16), none, none]
def certR178 : Array Score := #[some (34), some (9), some (9), some (34), some (34), some (9), some (9), some (34), some (34), some (9), some (9), some (34), none, none, some (-16), some (9), none, none, some (-16), none, none, some (-16), none, none]
def certR179 : Array Score := #[some (34), some (9), some (34), some (34), some (34), none, none, none, some (-16), none, none, none, some (9), some (34), some (34), some (34), some (-16), some (9), some (34), none, none, none, none, none]
def certR180 : Array Score := #[some (34), some (9), some (34), some (34), some (34), none, none, some (-16), some (9), none, none, none, some (-16), some (9), some (34), some (34), some (-16), some (9), some (34), none, none, none, none, none]
def certR181 : Array Score := #[some (34), some (9), some (34), some (34), some (34), none, none, some (-16), some (9), none, none, some (-16), some (-16), some (9), some (34), some (34), none, some (-16), some (9), none, none, none, none, none]
def certR182 : Array Score := #[some (34), some (9), some (34), some (34), some (34), none, some (-16), some (9), some (34), none, none, some (-16), none, some (-16), some (9), some (34), none, some (-16), some (9), none, none, none, none, none]
def certR183 : Array Score := #[some (34), some (9), some (34), some (34), some (34), none, some (-16), some (9), some (34), none, some (-16), some (9), none, some (-16), some (9), some (34), none, none, some (-16), none, none, none, none, none]
def certR184 : Array Score := #[some (34), some (9), some (34), some (34), some (34), some (-16), some (9), some (34), some (34), none, some (-16), some (9), none, none, some (-16), some (9), none, none, some (-16), none, none, none, none, none]
def certR185 : Array Score := #[some (34), some (9), some (34), some (34), some (34), some (-16), some (9), some (34), some (34), some (-16), some (9), some (34), none, none, some (-16), some (9), none, none, none, none, none, none, none, none]
def certR186 : Array Score := #[some (34), some (9), some (34), some (34), some (34), some (9), some (34), some (34), some (34), some (-16), some (9), some (34), none, none, none, some (-16), none, none, none, none, none, none, none, none]
def certR187 : Array Score := #[some (35), none, none, some (-15), some (10), none, some (-15), some (10), some (35), none, none, some (-15), some (10), some (35), some (35), some (35), none, none, some (-15), none, none, some (-15), none, none]
def certR188 : Array Score := #[some (35), none, none, some (-15), some (10), some (-15), some (10), some (35), some (35), none, none, some (-15), some (-15), some (10), some (35), some (35), none, none, some (-15), none, none, some (-15), none, none]
def certR189 : Array Score := #[some (35), none, none, some (-15), some (10), some (10), some (35), some (35), some (35), none, none, some (-15), none, some (-15), some (10), some (35), none, none, some (-15), none, none, some (-15), none, none]
def certR190 : Array Score := #[some (35), none, some (-15), some (10), some (35), none, none, some (-15), some (10), none, none, some (-15), some (10), some (35), some (35), some (35), none, none, some (-15), none, none, some (-15), none, none]
def certR191 : Array Score := #[some (35), none, some (-15), some (10), some (35), none, some (-15), some (10), some (35), none, none, some (-15), some (-15), some (10), some (35), some (35), none, none, some (-15), none, none, some (-15), none, none]
def certR192 : Array Score := #[some (35), none, some (-15), some (10), some (35), some (-15), some (10), some (35), some (35), none, none, some (-15), none, some (-15), some (10), some (35), none, none, some (-15), none, none, some (-15), none, none]
def certR193 : Array Score := #[some (35), none, some (-15), some (10), some (35), some (10), some (35), some (35), some (35), none, none, some (-15), none, none, some (-15), some (10), none, none, some (-15), none, none, some (-15), none, none]
def certR194 : Array Score := #[some (35), some (-15), some (10), some (35), some (35), none, none, some (-15), some (10), none, none, some (-15), some (-15), some (10), some (35), some (35), none, none, some (-15), none, none, some (-15), none, none]
def certR195 : Array Score := #[some (35), some (-15), some (10), some (35), some (35), none, some (-15), some (10), some (35), none, none, some (-15), none, some (-15), some (10), some (35), none, none, some (-15), none, none, some (-15), none, none]
def certR196 : Array Score := #[some (35), some (-15), some (10), some (35), some (35), some (-15), some (10), some (35), some (35), none, none, some (-15), none, none, some (-15), some (10), none, none, some (-15), none, none, some (-15), none, none]
def certR197 : Array Score := #[some (35), some (10), some (35), some (35), some (35), none, none, some (-15), some (10), none, none, some (-15), none, some (-15), some (10), some (35), none, none, some (-15), none, none, some (-15), none, none]
def certR198 : Array Score := #[some (35), some (10), some (35), some (35), some (35), none, some (-15), some (10), some (35), none, none, some (-15), none, none, some (-15), some (10), none, none, some (-15), none, none, some (-15), none, none]
def certR199 : Array Score := #[some (36), some (-39), some (-14), some (11), some (36), some (-39), some (-14), some (11), some (36), some (-39), some (-14), some (11), some (-39), some (-14), some (11), some (36), some (-39), some (-14), some (11), some (-39), some (-14), some (11), some (-39), some (-14)]
def certR200 : Array Score := #[some (36), some (-14), some (11), some (11), some (11), some (-14), some (11), some (11), some (11), some (-14), some (11), some (11), some (11), some (11), some (11), some (36), some (-14), some (11), some (11), some (-14), some (11), some (11), some (-14), some (11)]
def certR201 : Array Score := #[some (36), some (-14), some (11), some (11), some (11), some (11), some (11), some (11), some (36), some (-14), some (11), some (11), some (-14), some (11), some (11), some (11), some (-14), some (11), some (11), some (-14), some (11), some (11), some (-14), some (11)]
def certR202 : Array Score := #[some (36), some (11), some (11), some (11), some (36), some (-14), some (11), some (11), some (11), some (-14), some (11), some (11), some (-14), some (11), some (11), some (11), some (-14), some (11), some (11), some (-14), some (11), some (11), some (-14), some (11)]
def certR203 : Array Score := #[some (37), some (-13), some (-13), some (12), some (12), some (12), some (12), some (12), some (12), some (-13), some (-13), some (12), some (12), some (12), some (12), some (12), some (-13), some (-13), some (12), some (12), some (12), some (12), some (-13), some (-13)]
def certR204 : Array Score := #[some (37), some (12), some (12), some (12), some (12), some (-13), some (-13), some (12), some (12), some (-13), some (-13), some (12), some (12), some (12), some (12), some (12), some (12), some (12), some (12), some (-13), some (-13), some (12), some (-13), some (-13)]
def certR205 : Array Score := #[some (37), some (12), some (12), some (12), some (12), some (12), some (12), some (12), some (12), some (12), some (12), some (12), some (-13), some (-13), some (12), some (12), some (-13), some (-13), some (12), some (-13), some (-13), some (12), some (-13), some (-13)]
def certR206 : Array Score := #[some (38), none, none, some (-12), some (13), some (-12), some (13), some (13), some (38), none, none, some (-37), some (38), some (38), some (38), some (38), none, none, some (-12), some (-12), some (13), some (13), none, none]
def certR207 : Array Score := #[some (38), none, none, some (-12), some (13), some (38), some (38), some (38), some (38), none, none, some (-12), some (-12), some (13), some (13), some (38), none, none, some (-37), some (-12), some (13), some (13), none, none]
def certR208 : Array Score := #[some (38), some (-37), some (-12), some (13), some (13), some (-12), some (13), some (13), some (38), some (-37), some (-12), some (13), some (13), some (13), some (38), some (38), some (-37), some (-12), some (13), some (-12), some (13), some (13), some (-37), some (-12)]
def certR209 : Array Score := #[some (38), some (-37), some (-12), some (13), some (13), some (13), some (13), some (38), some (38), some (-37), some (-12), some (13), some (-12), some (13), some (13), some (38), some (-37), some (-12), some (13), some (-12), some (13), some (13), some (-37), some (-12)]
def certR210 : Array Score := #[some (38), some (-12), some (13), some (13), some (13), some (-12), some (13), some (13), some (13), some (-37), some (-12), some (13), some (38), some (38), some (38), some (38), some (-12), some (13), some (13), some (-12), some (13), some (13), some (-37), some (-12)]
def certR211 : Array Score := #[some (38), some (-12), some (13), some (13), some (13), some (-12), some (13), some (13), some (38), some (-37), some (-12), some (13), some (13), some (13), some (13), some (38), some (-12), some (13), some (13), some (-12), some (13), some (13), some (-37), some (-12)]
def certR212 : Array Score := #[some (38), some (-12), some (13), some (13), some (13), some (13), some (13), some (13), some (38), some (-12), some (13), some (13), some (-12), some (13), some (13), some (38), some (-37), some (-12), some (13), some (-12), some (13), some (13), some (-37), some (-12)]
def certR213 : Array Score := #[some (38), some (-12), some (13), some (13), some (13), some (38), some (38), some (38), some (38), some (-12), some (13), some (13), some (-12), some (13), some (13), some (13), some (-37), some (-12), some (13), some (-12), some (13), some (13), some (-37), some (-12)]
def certR214 : Array Score := #[some (38), some (-12), some (13), some (13), some (38), none, none, some (-12), some (13), none, none, some (-37), some (38), some (38), some (38), some (38), some (-12), some (13), some (13), none, none, some (-12), none, none]
def certR215 : Array Score := #[some (38), some (-12), some (13), some (13), some (38), some (-37), some (-12), some (13), some (13), some (-37), some (-12), some (13), some (13), some (13), some (38), some (38), some (-12), some (13), some (13), some (-37), some (-12), some (13), some (-37), some (-12)]
def certR216 : Array Score := #[some (38), some (-12), some (13), some (13), some (38), some (-12), some (13), some (13), some (13), some (-37), some (-12), some (13), some (13), some (13), some (13), some (38), some (-12), some (13), some (13), some (-12), some (13), some (13), some (-37), some (-12)]
def certR217 : Array Score := #[some (38), some (-12), some (13), some (13), some (38), some (13), some (13), some (13), some (38), some (-12), some (13), some (13), some (-12), some (13), some (13), some (13), some (-37), some (-12), some (13), some (-12), some (13), some (13), some (-37), some (-12)]
def certR218 : Array Score := #[some (38), some (-12), some (13), some (13), some (38), some (13), some (13), some (38), some (38), some (-12), some (13), some (13), some (-37), some (-12), some (13), some (13), some (-37), some (-12), some (13), some (-37), some (-12), some (13), some (-37), some (-12)]
def certR219 : Array Score := #[some (38), some (-12), some (13), some (13), some (38), some (38), some (38), some (38), some (38), some (-12), some (13), some (13), none, none, some (-12), some (13), none, none, some (-37), none, none, some (-12), none, none]
def certR220 : Array Score := #[some (38), some (13), some (13), some (13), some (38), some (-12), some (13), some (13), some (13), some (-12), some (13), some (13), some (-12), some (13), some (13), some (38), some (-12), some (13), some (13), some (-37), some (-12), some (13), some (-37), some (-12)]
def certR221 : Array Score := #[some (38), some (13), some (13), some (13), some (38), some (-12), some (13), some (13), some (38), some (-12), some (13), some (13), some (-12), some (13), some (13), some (13), some (-12), some (13), some (13), some (-37), some (-12), some (13), some (-37), some (-12)]
def certR222 : Array Score := #[some (38), some (13), some (13), some (38), some (38), some (-37), some (-12), some (13), some (13), some (-37), some (-12), some (13), some (-12), some (13), some (13), some (38), some (-12), some (13), some (13), some (-37), some (-12), some (13), some (-37), some (-12)]
def certR223 : Array Score := #[some (38), some (13), some (13), some (38), some (38), some (-12), some (13), some (13), some (38), some (-12), some (13), some (13), some (-37), some (-12), some (13), some (13), some (-37), some (-12), some (13), some (-37), some (-12), some (13), some (-37), some (-12)]
def certR224 : Array Score := #[some (38), some (38), some (38), some (38), some (38), none, none, some (-12), some (13), none, none, some (-12), some (-12), some (13), some (13), some (38), some (-12), some (13), some (13), none, none, some (-37), none, none]
def certR225 : Array Score := #[some (38), some (38), some (38), some (38), some (38), some (-12), some (13), some (13), some (13), some (-12), some (13), some (13), some (-12), some (13), some (13), some (13), some (-12), some (13), some (13), some (-37), some (-12), some (13), some (-37), some (-12)]
def certR226 : Array Score := #[some (38), some (38), some (38), some (38), some (38), some (-12), some (13), some (13), some (38), some (-12), some (13), some (13), none, none, some (-12), some (13), none, none, some (-12), none, none, some (-37), none, none]
def certArray : Array (Array Score) := #[certR0, certR1, certR2, certR3, certR4, certR5, certR6, certR7, certR8, certR9, certR10, certR11, certR12, certR13, certR14, certR15, certR16, certR17, certR18, certR19, certR20, certR21, certR22, certR23, certR24, certR25, certR26, certR27, certR28, certR29, certR30, certR31, certR32, certR33, certR34, certR35, certR36, certR37, certR38, certR39, certR40, certR41, certR42, certR43, certR44, certR45, certR46, certR47, certR48, certR49, certR50, certR51, certR52, certR53, certR54, certR55, certR56, certR57, certR58, certR59, certR60, certR61, certR62, certR63, certR64, certR65, certR66, certR67, certR68, certR69, certR70, certR71, certR72, certR73, certR74, certR75, certR76, certR77, certR78, certR79, certR80, certR81, certR82, certR83, certR84, certR85, certR86, certR87, certR88, certR89, certR90, certR91, certR92, certR93, certR94, certR95, certR96, certR97, certR98, certR99, certR100, certR101, certR102, certR103, certR104, certR105, certR106, certR107, certR108, certR109, certR110, certR111, certR112, certR113, certR114, certR115, certR116, certR117, certR118, certR119, certR120, certR121, certR122, certR123, certR124, certR125, certR126, certR127, certR128, certR129, certR130, certR131, certR132, certR133, certR134, certR135, certR136, certR137, certR138, certR139, certR140, certR141, certR142, certR143, certR144, certR145, certR146, certR147, certR148, certR149, certR150, certR151, certR152, certR153, certR154, certR155, certR156, certR157, certR158, certR159, certR160, certR161, certR162, certR163, certR164, certR165, certR166, certR167, certR168, certR169, certR170, certR171, certR172, certR173, certR174, certR175, certR176, certR177, certR178, certR179, certR180, certR181, certR182, certR183, certR184, certR185, certR186, certR187, certR188, certR189, certR190, certR191, certR192, certR193, certR194, certR195, certR196, certR197, certR198, certR199, certR200, certR201, certR202, certR203, certR204, certR205, certR206, certR207, certR208, certR209, certR210, certR211, certR212, certR213, certR214, certR215, certR216, certR217, certR218, certR219, certR220, certR221, certR222, certR223, certR224, certR225, certR226]
def cert (i : Fin 227) : Row := fun s => certArray[i.val]![s.val]!
def parallel (a b : Row) : Row := evalRow parTerms (inputs a b zero)
def introduce (a b c : Row) : Row := evalRow introTerms (inputs a b c)
def good (r : Row) : Prop := sle (some 39) (r 0)
instance (r : Row) : Decidable (good r) := by unfold good; infer_instance
def nonnegative (r : Row) : Prop := sle (some 0) (r 0)
def floorEmpty (r : Row) : Row := fun i => if i = 0 then smax (some 0) (r i) else r i
def cached (r : Row) : Row := let a := Array.ofFn r; fun i => a[i.val]!
theorem cached_eq (r : Row) : cached r = r := by
  funext i
  have h : i.val < (Array.ofFn r).size := by simp
  simp [cached, getElem!_pos, h, Array.getElem_ofFn]
def Covered (r : Row) : Prop := good r ∨ (let b := cached (floorEmpty r); (List.finRange 227).any (fun i => decide (rowLe (cert i) b)) = true)
instance (r : Row) : Decidable (Covered r) := by unfold Covered; infer_instance
def weights : Array Int := #[-39,-14,-14,-14,-14,-14,-14,-14,-14,11,11,11,-14,-14,-14,-14,11,11,11,11,11,11,36,36]
def rootScore (r : Row) : Score := (List.finRange 24).foldl (fun x i => smax x (sadd (some (weights[i.val]!)) (r i))) none
def rootOK (r : Row) : Prop := sle (some 0) (rootScore r)
instance (r : Row) : Decidable (rootOK r) := by unfold rootOK; infer_instance
theorem floor_le {a b : Row} (hle : rowLe a b) (h : nonnegative b) : rowLe (floorEmpty a) b := by
  intro i
  simp only [floorEmpty]
  split
  · rename_i hi
    subst i
    have hm := smax_mono h (hle 0)
    cases e : b 0 with
    | none => simp [nonnegative,e,sle] at h
    | some x => simpa [e,smax] using hm
  · exact hle i
theorem sound {a b : Row} (h : rowLe a b) (h0 : nonnegative b) (hn : ¬good b) (hc : Covered a) : ∃ i : Fin 227, rowLe (cert i) b := by
  cases hc with
  | inl g => exact False.elim (hn (sle_trans g (h 0)))
  | inr e =>
    obtain ⟨i,_,hi⟩ := List.any_eq_true.mp e
    have hm : rowLe (cert i) (cached (floorEmpty a)) := of_decide_eq_true hi
    rw [cached_eq] at hm
    exact ⟨i,fun s => sle_trans (hm s) (floor_le h h0 s)⟩
theorem fold_mono {a b : Row} (h : rowLe a b) (l : List (Fin 24)) (x y : Score) (hxy : sle x y) :
    sle (l.foldl (fun x i => smax x (sadd (some (weights[i.val]!)) (a i))) x)
        (l.foldl (fun y i => smax y (sadd (some (weights[i.val]!)) (b i))) y) := by
  induction l generalizing x y with
  | nil => exact hxy
  | cons i l ih =>
    simp only [List.foldl_cons]
    apply ih
    apply smax_mono hxy
    exact sadd_mono (by simp [sle]) (h i)
theorem root_mono {a b : Row} (h : rowLe a b) : sle (rootScore a) (rootScore b) :=
  fold_mono h _ _ _ (by simp [sle])
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem base_checked : Covered zero := by native_decide
theorem roots_checked : ∀ i : Fin 227, rootOK (cert i) := by native_decide
def easyTerm : Term := (-13, [(0,0),(1,0),(2,0)])
def easy (a b c : Row) : Prop := sle (some 39) (evalTerm (inputs a b c) easyTerm)
instance (a b c : Row) : Decidable (easy a b c) := by unfold easy; infer_instance
theorem left_le (a b : Score) : sle a (smax a b) := by cases a <;> cases b <;> simp [sle,smax] <;> omega
theorem easy_sound {a b c : Row} (h : easy a b c) : Covered (introduce a b c) := by
  apply Or.inl
  unfold good introduce evalRow
  change sle (some 39) (smax (evalTerm (inputs a b c) easyTerm) _)
  exact sle_trans h (left_le _ _)

def indices := List.finRange 227
theorem mem_prefix (i : Fin 227) (n : Nat) (h : i.val < n) :
    i ∈ indices.take n := by
  apply List.mem_take_iff_getElem.mpr
  have hm : i.val < min n indices.length := by simp [indices]; omega
  exact ⟨i.val, hm, by simp [indices]⟩
theorem mem_indices (i : Fin 227) : i ∈ indices := by
  exact List.mem_of_mem_take (mem_prefix i 227 i.isLt)
def p0 (i : Fin 227) : Nat := ((cert i 0).getD 0).toNat
theorem p0_ok : ∀ i : Fin 227, cert i 0 = some (Int.ofNat (p0 i)) := by native_decide
def cutTable : Array Nat := #[0,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,5,5,5,17,26,35,35,39,45,51,63,69,87,96,103,118,160,187,199,203,206,227,227,227,227,227,227,227,227,227,227,227,227,227,227]
def cutoff (t : Nat) : Nat := cutTable[t]!
theorem cutoff_check : ∀ (t : Fin 53) (k : Fin 227), cutoff t.val ≤ k.val → t.val ≤ p0 k := by native_decide
theorem cutoff_valid (t : Nat) (ht : t < 53) (k : Fin 227) (hk : cutoff t ≤ k.val) : t ≤ p0 k :=
  cutoff_check ⟨t,ht⟩ k hk
def parThresh (i : Fin 227) : Nat := 39 - p0 i
def introThresh (i j : Fin 227) : Nat := 52 - (p0 i + p0 j)
theorem par_easy (i j : Fin 227) (h : 39 ≤ p0 i + p0 j) : Covered (parallel (cert i) (cert j)) := by
  apply Or.inl
  unfold good parallel evalRow
  change sle (some 39) (smax (evalTerm (inputs (cert i) (cert j) zero) (0,[(0,0),(1,0)])) none)
  simp [evalTerm,evalList,inputs,sadd,smax,sle,p0_ok]
  omega
theorem intro_easy (i j k : Fin 227) (h : 52 ≤ p0 i + p0 j + p0 k) : Covered (introduce (cert i) (cert j) (cert k)) := by
  apply easy_sound
  simp [easy,easyTerm,evalTerm,evalList,inputs,sadd,sle,p0_ok]
  omega
def parWit : Array ByteArray := #[
  "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9fa0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebfc0c1c2c3c4c5c6c7c8c9cacbcccdcecfd0d1d2d3d4d5d6d7d8d9dadbdcdddedfe0e1e2".toUTF8,
  "0123484a515859606b615a6e6f5b5d655e585981835a5b5d985ea1a4a7a9abadb4b6b8c76b6e6fbbbdbec1c5c6bcbcbfbfc0c0".toUTF8,
  "02481c575a58576058615a5abca55a65b57f57d2bd86a55ac5b5".toUTF8,
  "034a571d5b5759605961a2bc5b5bb5655b5780bbd5a28bb5c65b".toUTF8,
  "04515a5b21a2a560bc615a5d5e5b5d655ea2a5bec15a5b97e19a".toUTF8,
  "05585857a2".toUTF8,
  "06595759a5".toUTF8,
  "0760606060".toUTF8,
  "086b5859bc".toUTF8,
  "0961616161".toUTF8,
  "0a5a5aa25a".toUTF8,
  "0b6e5abc5d".toUTF8,
  "0c6fbc5b5e".toUTF8,
  "0d5ba55b5b".toUTF8,
  "0e5d5ab55d".toUTF8,
  "0f65656565".toUTF8,
  "105eb55b5e".toUTF8,
  "11587f57a2".toUTF8,
  "12595780a5".toUTF8,
  "1381d2bbbe".toUTF8,
  "1483bdd5c1".toUTF8,
  "155a86a25a".toUTF8,
  "165ba58b5b".toUTF8,
  "175d5ab597".toUTF8,
  "1898c5c6e1".toUTF8,
  "195eb55b9a".toUTF8,
  "1aa1".toUTF8,
  "1ba4".toUTF8,
  "1ca7".toUTF8,
  "1da9".toUTF8,
  "1eab".toUTF8,
  "1fad".toUTF8,
  "20b4".toUTF8,
  "21b6".toUTF8,
  "22b8".toUTF8,
  "23c7".toUTF8,
  "246b".toUTF8,
  "256e".toUTF8,
  "266f".toUTF8,
  "27bb".toUTF8,
  "28bd".toUTF8,
  "29be".toUTF8,
  "2ac1".toUTF8,
  "2bc5".toUTF8,
  "2cc6".toUTF8,
  "2dbc".toUTF8,
  "2ebc".toUTF8,
  "2fbf".toUTF8,
  "30bf".toUTF8,
  "31c0".toUTF8,
  "32c0".toUTF8,
  "33".toUTF8,
  "34".toUTF8,
  "35".toUTF8,
  "36".toUTF8,
  "37".toUTF8,
  "38".toUTF8,
  "39".toUTF8,
  "3a".toUTF8,
  "3b".toUTF8,
  "3c".toUTF8,
  "3d".toUTF8,
  "3e".toUTF8,
  "3f".toUTF8,
  "40".toUTF8,
  "41".toUTF8,
  "42".toUTF8,
  "43".toUTF8,
  "44".toUTF8,
  "45".toUTF8,
  "46".toUTF8,
  "47".toUTF8,
  "48".toUTF8,
  "49".toUTF8,
  "4a".toUTF8,
  "4b".toUTF8,
  "4c".toUTF8,
  "4d".toUTF8,
  "4e".toUTF8,
  "4f".toUTF8,
  "50".toUTF8,
  "51".toUTF8,
  "52".toUTF8,
  "53".toUTF8,
  "54".toUTF8,
  "55".toUTF8,
  "56".toUTF8,
  "57".toUTF8,
  "58".toUTF8,
  "59".toUTF8,
  "5a".toUTF8,
  "5b".toUTF8,
  "5c".toUTF8,
  "5d".toUTF8,
  "5e".toUTF8,
  "5f".toUTF8,
  "60".toUTF8,
  "61".toUTF8,
  "62".toUTF8,
  "63".toUTF8,
  "64".toUTF8,
  "65".toUTF8,
  "66".toUTF8,
  "67".toUTF8,
  "68".toUTF8,
  "69".toUTF8,
  "6a".toUTF8,
  "6b".toUTF8,
  "6c".toUTF8,
  "6d".toUTF8,
  "6e".toUTF8,
  "6f".toUTF8,
  "70".toUTF8,
  "71".toUTF8,
  "72".toUTF8,
  "73".toUTF8,
  "74".toUTF8,
  "75".toUTF8,
  "76".toUTF8,
  "77".toUTF8,
  "78".toUTF8,
  "79".toUTF8,
  "7a".toUTF8,
  "7b".toUTF8,
  "7c".toUTF8,
  "7d".toUTF8,
  "7e".toUTF8,
  "7f".toUTF8,
  "80".toUTF8,
  "81".toUTF8,
  "82".toUTF8,
  "83".toUTF8,
  "84".toUTF8,
  "85".toUTF8,
  "86".toUTF8,
  "87".toUTF8,
  "88".toUTF8,
  "89".toUTF8,
  "8a".toUTF8,
  "8b".toUTF8,
  "8c".toUTF8,
  "8d".toUTF8,
  "8e".toUTF8,
  "8f".toUTF8,
  "90".toUTF8,
  "91".toUTF8,
  "92".toUTF8,
  "93".toUTF8,
  "94".toUTF8,
  "95".toUTF8,
  "96".toUTF8,
  "97".toUTF8,
  "98".toUTF8,
  "99".toUTF8,
  "9a".toUTF8,
  "9b".toUTF8,
  "9c".toUTF8,
  "9d".toUTF8,
  "9e".toUTF8,
  "9f".toUTF8,
  "a0".toUTF8,
  "a1".toUTF8,
  "a2".toUTF8,
  "a3".toUTF8,
  "a4".toUTF8,
  "a5".toUTF8,
  "a6".toUTF8,
  "a7".toUTF8,
  "a8".toUTF8,
  "a9".toUTF8,
  "aa".toUTF8,
  "ab".toUTF8,
  "ac".toUTF8,
  "ad".toUTF8,
  "ae".toUTF8,
  "af".toUTF8,
  "b0".toUTF8,
  "b1".toUTF8,
  "b2".toUTF8,
  "b3".toUTF8,
  "b4".toUTF8,
  "b5".toUTF8,
  "b6".toUTF8,
  "b7".toUTF8,
  "b8".toUTF8,
  "b9".toUTF8,
  "ba".toUTF8,
  "bb".toUTF8,
  "bc".toUTF8,
  "bd".toUTF8,
  "be".toUTF8,
  "bf".toUTF8,
  "c0".toUTF8,
  "c1".toUTF8,
  "c2".toUTF8,
  "c3".toUTF8,
  "c4".toUTF8,
  "c5".toUTF8,
  "c6".toUTF8,
  "c7".toUTF8,
  "c8".toUTF8,
  "c9".toUTF8,
  "ca".toUTF8,
  "cb".toUTF8,
  "cc".toUTF8,
  "cd".toUTF8,
  "ce".toUTF8,
  "cf".toUTF8,
  "d0".toUTF8,
  "d1".toUTF8,
  "d2".toUTF8,
  "d3".toUTF8,
  "d4".toUTF8,
  "d5".toUTF8,
  "d6".toUTF8,
  "d7".toUTF8,
  "d8".toUTF8,
  "d9".toUTF8,
  "da".toUTF8,
  "db".toUTF8,
  "dc".toUTF8,
  "dd".toUTF8,
  "de".toUTF8,
  "df".toUTF8,
  "e0".toUTF8,
  "e1".toUTF8,
  "e2".toUTF8
]

def introWit : Array ByteArray := #[
  "012348474e586760686a5a6d6a6a726a6a587d81825a82908d8da1a3a7a6ab82b1af8dc7bcc2c8bba6becbafccbfd0bfd7d3d8e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e300e3e3e3e3e3e3e3e302e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e30505e3e3e3e3e3e305e3050a07e3e30705e3e3e3e3e30a0ae30a0202e30ae3e3e3e3e3e3e3e3e3e3e3e3e31105e313e307e3e3e3e3e3150a02e3e3e3e3e3e31ae3e31ce31ee3e31c1c1a1e13e3e3e3e3e3e3e31ae3e3e327271ae329e329e31e1e23c7e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e306e3e3e30be3e3e3e3e3e306e3e30be3e3e3e3e3e3e31be325e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e32d2de3e3e333e335e3e3e3e3e3e3e3e31be33fe3e3e32de33900e3e3e3e346e3e3492de357e357e35a5ae3e3e360e360e3e3606060e3e3603fe3e3e3e3e3e3e3e3e3e3e3e35846e3e3e3e3e3e346461b5a60e3e33f33e3e3e3e3e35a4949352d2de349e3e3e3e3e3e377e3e37857e3e357468581e33fe3e3e3865a5a492de3e3a0e3e3a278e3a8a2ac86bb606060778581e3a0e3a2e3a7bb57e3e3a7bba257be60be60ac5c504ae3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e303e3e3e3e3e3e3e3e357e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e35757e3e3e3e3e3e357e31ba260e3e36057e3e3e3e3e3a2a2e3a25757e35ae3e3e3e3e3e3e3e3e3e3e3e3e35757e3bbe360e3e3e3e3e3a2a25747e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e31ae3e3e315e3e3e3e3e3e305e3e302e3e3e3e3e3e3e31ae315e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e31111e3e3e31ae31ce3e3e3e3e3e3e3e345e327e3e3e311e31e00e3e3e3e31ae3e31c11e357e357e35a5ae3e3e3bbe3a6e3e35858bbe3e35827e3e3e3e3e3e3e3e3e3e3e3e37657e3e3e3e3e3e31a1a1a6001e3e3011ae3e3e3e3e35a1c1c1c1111e315e3e3e3e3e3e376e3e37857e3e31a1abe01e301e3e3e3865a1c1c114fe3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e312e3e3e317e3e3e3e3e3e303e3e304e3e3e3e3e3e3e312e317e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e32d2de3e3e333e335e3e3e3e3e3e3e3e31be33fe3e3e32de32000e3e3e3e32ee3e3302de357e357e35a5ae3e3e360e360e3e3606060e3e3603fe3e3e3e3e3e3e3e3e3e3e3e36034e3e3e3e3e3e32e2e126001e3e3012ee3e3e3e3e33a3030302d2de317e3e3e3e3e3e3a2e3e35757e3e3572eab01e301e3e3e35a5a5a302d59e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e306e3e3e3e3e3e3e3e357e3e3e3e3e3e3e367e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e31ae3e3e31ce3e3e3e3e3e31ae3e311e3e3e3e3e3e3e345e31ce3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e31a1ae3e3e357e358e3e3e3e3e3e3e3e345e376e3e3e31ae35a05e3e3e3e357e3e3581ae3a0e378e3a7a761e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e300e3e3e3e3e3e3e3e361e3e3e3e3e3e3e369e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e31be3e3e335e3e3e3e3e3e31be3e32de3e3e3e3e3e3e357e335e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e35757e3e3e357e3a2e3e3e3e3e3e3e3e357e3a2e3e3e357e35a06e3e3e3e357e3e3a257e37ae357e3a8a76ae3e3e3e3e3e3e3e31ae3e31a1ae31c11e3e3e31ae31ae32911e3e3e345e31ae31c1158e3e31ae345e3455a1ce3e3e3e31a1ae3e3e357e357e3e358581a1ae357e3576058e3e376e3e35757e3456076e358581ae35a00e3e378e357e3a7581ae357e35776a7a75be3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e30de3e3e3e3e3e3e3e3a5e3e3e3e3e3e3e370e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e31de3e3e33be3e3e3e3e3e31de3e332e3e3e3e3e3e3e359e33ce3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3a5a5e3e3e3a5e3bce3e3e3e3e3e3e3e359e3bce3e3e3a5e35d0ce3e3e3e3a5e3e3bca5e3a5e3a5e3bfbf6ce3e3e3e3e3e3e3e31be3e32306e3250be3e3e31be306e3390be3e3e31be306e3490b60e3e323e357e31b5025e3e3e3e32d2de3e3e346e333e3e349352d2de357e3335a35e3e3a2e3e35746e357603fe35a492de33900e3e378e346e386492de357e357a25a5a6ae3e3e3e3e3e3e3e31ae3e30505e31502e3e3e31ae305e31e02e3e3e31ae305e3150258e3e305e345e31a1e15e3e3e3e31111e3e3e31ae31ae3e31c1c1111e357e31a5a1ce3e376e3e31a1ae3456027e31c1c11e31e00e3e378e31ae3861c11e357e357585a5a75e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e31de3e3e321e3e3e3e3e3e316e3e319e3e3e3e3e3e3e31de321e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e35b5be3e3e3a5e3b5e3e3e3e3e3e3e3e359e364e3e3e35be35d0de3e3e3e35be3e35e5be3a5e3a5e3b5b56ce3e3e3e3e3e3e3e31de3e32616e32119e3e3e328e316e32b19e3e3e31de316e3211964e3e326e359e31d5d21e3e3e3e33636e3e3e336e361e3e33b643636e361e3616564e3e3bce3e3a536e359bf64e3b53b36e35d00e3e3a5e336e3b53b36e3a5e3a5bcb5b56ce3e3e3e3e3e3e3e312e3e30c03e31704e3e3e31be303e32004e3e3e312e303e3170460e3e30ce31be3122017e3e3e3e32d2de3e3e32ee333e3e330352d2de334e3333a35e3e360e3e3572ee31b603fe35a302de32000e3e357e32ee35a302de357e357a25a5a59e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e312e3e3e3e3e3e3e3e3577de3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e345e3e3e31ce3e3e3e3e3e31ae3e311e3e3e3e3e3e3e345e31ce3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e31a1ae3e3e357e358e3e3e3e3e3e3e3e345e376e3e3e31ae35a01e3e3e3e357e3e3581a83e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e300e3e3e3e3e3e3e3e3bd8205e31a11e31ae31a1ae31c1a1a1c271ae345e345e3451c4c1ae357e345e3455a581a58571c57e345e34560581a575858571a575758577657a7a7765857577657bb57bb76e3577676585757e3456076a7587657e36000a0a178a757d6a776575be3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e316e3e3e3e3e3e3e3e3a582e3e3e3e3e3e3e3e31ae3e30505e31502e3e3e345e305e31e02e3e3e31ae305e3150258e3e305e345e31a1e15e3e3e3e31111e3e3e31ae31ae3e31c1c1111e357e31a5a1ce3e376e3e31a1ae3016001e31c1c11e30100e3e378e31ae3861c1191e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e31de3e3e321e3e3e3e3e3e316e3e319e3e3e3e3e3e3e31de321e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e35b5be3e3e3a5e3b5e3e3e3e3e3e3e3e359e364e3e3e35be35d01e3e3e3e35be3e35e5b8e0ce31619e31de3362ae33b3d1f212c22e31de34de31f215522e359e35be31f5d5e226f383c3de361e35b655ea536b53b3d3da5a5bc5bbc61b5b55e653d3dbc61bf616565e3a5c0bcbca95be361c36fb5b65e3de36500a5bca9bf5bb5b65e3d8ee3e3e3e3e3e3e3e312e3e30c03e31704e3e3e31be303e32004e3e3e312e303e3170460e3e30ce31be3122017e3e3e3e32d2de3e3e32ee333e3e330352d2de334e3333a35e3e360e3e3572ee3016001e35a302de30100e3e357e32ee35a302da4e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e31ba3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e357e3e3e358e3e3e3e3e3e357e3e31ae3e3e3e3e3e3e357e358e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e37878e3e3e378e3a1e3e3e3e3e3e3e3e357e376e3e3e378e3a71aa9e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e31da6e3e3e3e3e3e3e3e345e3e31a1ae31c11e3e3e345e31ae35a11e3e3e357e31ae31c1176e3e31ae357e3455a1ce3e3e3e31a1ae3e3e357e357e3e358581a1ae357e357a758e3e376e3e37857e345bb76e37f581ae35a01ade3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e31f8205e30502e31ae31a1ae31c0505151502e31ae345e305151e02e357e31ae3051e1502581a1c05e345e31a1e151a1a1c1c11115757581a581a5a5a1c1c11117657601a5a1ce3577658581a1ae30160015a1c1c11e30100b2e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e35be3e3e35ee3e3e3e3e3e31fe3e322e3e3e3e3e3e3e35be35ee3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e35b5be3e3e3aae3b7e3e3e3e3e3e3e3e3a9e3b2e3e3e35be3b61fb0e3e3e3e3e3e3e3e31de3e34b16e32119e3e3e359e316e35d19e3e3e31de316e3211989e3e34be359e31d5d21e3e3e3e35b5be3e3e35be3a5e3e35eb55b5be3a5e3a5b5b5e3e3bce3e3a55be359bf64e3b55e5be35d018e0ce30304e312e32e12e3300c03171704e312e31be303172004e31be312e3032017046033350ce31be3122017572e5a302d2d5734a22ea2335a3a30352d2d603460333a35e35760a2a2572ee30160015a5a302de30100c7e3e3e3e3e3e3e3e359e3e36159e36461e3e3e359e359e36e61e3e3e37be359e38861bce3e361e37be37bbf64e3e3e3e3a5a5e3e3e3a5e3a5e3e3bcbca5a5bce3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e357e3e3e337e3e3e3e3e3e31be3e333e3e3e3e3e3e3e357e360e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e35757c4e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e31de3e3e33be3e3e3e3e3e31de3e336e3e3e3e3e3e3e359e364e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3a5a5c9e3e3e3e3e3e3e3e31be3e32306e3250be3e3e357e306e3390be3e3e31be306e3490b60e3e323e357e31b5025e3e3e3e32d2de3e3e346e333e3e349352d2dbde3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3a6e3e3e3e3e3e3e3e345e3e35745e3581ae3e3e345e345e3601ae3e3e357e345e3581a76e3e357e357e357a758e3e3e3e35757c1e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3cb1ae31a11e345e35745e3581a1a1c1c11e345e345e31a1c5a11e357e345e31a5a1c117657581ae357e3455a1c575758581a1ab0e3e3e3e3e3e3e3e35be3e3531fe35e22e3e3e361e31fe36522e3e3e35be31fe35e22c0e3e353e3a9e35bb65ee3e3e3e35b5bcd26e31619e31de3361de33b2616212119e31de359e316215d19e359e31de3165d211964616426e359e31d5d21a536b53b3636c0e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e31be3e3e3a2e3e3e3e3e3e31be3e357e3e3e3e3e3e3e357e3a2d1e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e357e3e3e335e3e3e3e3e3e31be3e32de3e3e3e3e3e3e357e335c0e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e359e3e3e3b5e3e3e3e3e3e31de3e35be3e3e3e3e3e3e359e3b5dae3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e359e3e3e33ce3e3e3e3e3e31de3e332e3e3e3e3e3e3e359e33cd4e3e3e3e3e3e3e3e31be3e32e12e3352de3e3e357e312e3392de3e3e31be312e35a2da2e3e32ee357e31b5a35d9e3e3e3e3e3e3e3e31be3e32e12e3352de3e3e31be312e3392de3e3e31be312e35a2da2e3e32ee357e31b5a35e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e357e3e3e3a2e3e3e3e3e3e357e3e357e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e357e3e3e3a2e3e3e3e3e3e357e3e333e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e359e3e3e3bce3e3e3e3e3e359e3e3a5e3e3e3e3e3e3e3e3e3e3e3e3e357e3e3461be3352de3e3e357e31be35a2de3e3e357e31be35a2da2e3e346e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e37be3e3e3bce3e3e3e3e3e359e3e3a5e3e3e3e3e3e3e3e3e3e3e3e3e357e3e3341be36033e3e3e357e31be36033e3e3e357e31be3a233a2e3e334e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3a9e3e3e3b6e3e3e3e3e3e35be3e35be3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3a9e3e3e3b6e3e3e3e3e3e35be3e33ee3e3e3e3e3e3e3e3e3e3e3e3e359e3e34b1de33c32e3e3e37be31de35d32e3e3e359e31de35d32bce3e34be3e3e3e3e3e3e3e3e359e3e3361de36436e3e3e359e31de36536e3e3e359e31de3b536bce3e336e32ee3122de31be3571be3a22e125a352de31be357e3125a392de37ae31be3125a5a2da257a22ee32ee3122de31be3571be3a22e125a352de31be357e3125a392de37ae31be3125a5a2da257a22ee3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e379e3e3e3bce3e3e3e3e3e379e3e361e3e3e3e3e3e3e3e3e357e3e35757e36033e3e3e357e357e36033e3e3e357e357e3a233e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3bde3e3e3c0e3e3e3e3e3e361e3e361e334e31b33e357e35757e3a2341ba26033e357e357e31ba26033e37ae357e31ba8a233e3e3e3e3e3e3e3e3e361e3e35b5be3653ee3e3e3bde35be3653ee3e3e3a9e35be3b63ee336e31d36e359e3a559e3bc361db56436e359e379e31db56536e3a4e359e31db5b536e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e357e3e3e3a2e3e3e3e3e3e357e3e357e3e3e3e3e3e3e3e3e379e3e3a579e3bc61e3e3e379e379e3bf61e3e3e379e379e3bc61e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e37be3e3e3bce3e3e3e3e3e359e3e3a5e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e359e3e3e3bce3e3e3e3e3e359e3e3a5e3e3e3e3e3e3e3e3e357e3e3571be3a257e3e3e357e31be3a757e3e3e37ae31be3a257e3e3e3e3e3e3e3e3e357e3e3461be3352de3e3e357e31be35a2de3e3e357e31be35a2de3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e31ae3451ae345e35745e358574558581ae345e345e301586001e357e345e301a75801e3e3e3e3e3e3e3e3e361e3e36161e3c061e3e3e361e361e3c361e3e3e3bde361e3c061e340e32840e379e3a579e3bc4028646440e379e379e301646d01e379e379e301b16401e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3a9e3e3e3b6e3e3e3e3e3e35be3e35be3e3e3e3e3e3e3e3e359e3e35b1de3b55be3e3e359e31de3b55be3e3e380e31de3b55be3e3e3e3e3e3e3e3e359e3e34b1de33c32e3e3e37be31de35d32e3e3e359e31de35d32e32ee3122de31be3571be3a22e125a352de31be357e3125a392de37ae31be3125a5a2de3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e33de31f22e35be35b5be35e3d1f5e5e22e35be361e3015e6501e3a9e35be301b65e01000002000005050005000a0a00000a00001101000015000100001a1a1c011e001e0100e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3a0e3e3e3a2e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3a4e3e3e3bce3e3e3e3e3e3e3e3e3e37ae3e37a7ae3a257e3e3e37ae37ae3a757e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3a9e3e3e3c0e3e346e31b2de357e35757e3a2461b5a352de357e357e31b5a5a2de3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3dbe3e3e3b8e3e3e3e3e3e3e3e3e3e3a9e3e38b8be3b75be3e3e3a9e38be3b75be34be31d32e359e3a559e3bc4b1d5d3c32e359e37be31d5d5d32032e57122d571b60571ba2a22e125a352d571bbb57a2125a392de3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e357e35757e3a0e37857e3a25757a2a257e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e357e35757e37ae35757e3a25757a2a257e3e3e3e3e3e3e3e3e37be3e3a559e3bca5e35be35b5be3a9e3aaa9e3c05b5bb6b65be35be35b5be3a9e3a9a9e3c05b5bb6b65be3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e361e3bd61e3e3e3e3e3e361e3a661e3e3e3e3e3e3e3e3e3e3e361e35961e361e35961e361e3bd61e3e3e3e3e3e3e3e3e3e3e361e35961e340e32840e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e306595779610646575733e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e30646571b2de346e31b2d051a1a1a110d5ba561610961610101e3e3e3e3e3e3e3e3e3e309406101010634571b2de3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e30d5ba55b3e0d4ba51d32e34be31d320c36a51d32032e57122d032e57122de3e3e3e3e30d4b5b1619e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e379e379a5e3e3e3e3e3e3e3e3e3e3e37ae37a57e357e35757e3e3e3e3e3e3e3e3e3e31257571b570646571b2de38ae3c1ad1483bd0101e3e3e3e3e30940610101e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e38be38b5be35be35b5b165ba51d5b0d4ba51d32032e57122de3e3e3e3e3a0e3e3e3e3e3a51b7ae3e3e3aa1da5e3ae1f8be3bde3611d611d611b791f8a1483e3e3e3a0e3e3e3a5e3e3e3a9e3bd1a57e3e3e3e3e3a928bd28a51a57e3c12a61e3c12a61e3ae1f5f1f53".toUTF8,
  "23c7e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e308e3e3e30ee3e3e3e3e3e308e3e30ee3e3e3e3e3e3e324e320e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e32f2fe3e3e337e339e3e3e3e3e3e3e3e333e341e3e3e32fe32000e3e3e3e348e3e3502fe358e358e35c5ce3e3e362e360e3e3626062e3e36241e3e3e3e3e3e3e3e3e3e3e3e35858e3e3e3e3e3e34848465a60e3e34137e3e3e3e3e3505050392f2fe320e3e3e3e3e3e37ce3e37f58e3e358488f81e341e3e3e3935c5a502fe3e3a1e3e3a77fe3aba7b393be6260627c8581e3a0e3bbe3a7bb57e3e3a7606046bebeababb35c5cc7e3e3e3e3e3e3e3e359e3e3644ae35d51e3e3e359e34ae35d51e3e3e359e34ae35d51bfe3e364e37ee359965de3e3e3e3bcbce3e3e3bce3bce3e3bfbfbcbce3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e359e3e3e3b5e3e3e3e3e3e359e3e3b5e3e3e3e3e3e3e3e3e346e3e34846e3392fe3e3e357e346e3392fe3e3e357e346e35a2fe3e3e3e3e3e3e3e3e338e3e35231e35d21e3e3e359e331e35d21e3e3e359e331e35d21e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e358e34637e3e3e3e3e3e3e3e3e3e3e364e34a51e348e3462fe3e3e3e3e3e35ee33d5ee352e33121e3e3e3e3e3e3e3e3e3e3e3e3e3e3e30858585758e3e3e3e3e3e348e3462fe3e3e3e3e3105eb53d5ee352e33121e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e358e35758e3e3e3e3e3084858462fe3e3e3e3e3e35ee35b5e1052b53121e3c0e3e3e3e3e364e3e3e37ce3e32458e399225ee3e3e3e3e3e3e3e3e3bce3bce3e3e3e3e3e3e3bce3e3e3bce3e3e3e3e3c0e3c031bc31bce3e3e338e33de3e3e3e3e3e3e3e333e342e3e3e331e32200e3e3e3e34ae3e35331e359e359e35f5fe3e3e363e361e3e3636163e3e36342e3e3e3e3e3e3e3e3e3e3e3e35959e3e3e3e3e3e34a4a465b61e3e34238e3e3e3e3e35353533d3131e322e3e3e3e3e3e37ee3e38059e3e3594a9283e342e3e3e39c5f5b5331e3e3a4e3e3a980e3ada9ba9cc16361637e8a83e3a0e3bde3a9bd57e3e3a9616146c1c1adadba5f5f".toUTF8,
  "51e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e304e3e3e3e3e3e3e3e35ae3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3a2a2e3e3e3e3e3e3a2e3575a60e3e360a2e3e3e3e3e35a5ae35a5a5ae320e3e3e3e3e3e3e3e3e3e3e3e3e3a2a2e3bee360e3e3e3e3e35a5a5ae3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3a5e3e3e35de3e3e3e3e3e3a5e3e35de3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3a2e3e3e3e3e3e3e35ee3e3e3e3e3e3e3e3e3e3e3e3e3a2e3e3e3e3e35ee3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e304e3e3e3e3e3e3e3e35be3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3a5a5e3e3e3e3e3e3a5e3575b61e3e361a5e3e3e3e3e35b5be35b5b5be322e3e3e3e3e3e3e3e3e3e3e3e3e3a5a5e3c1e361e3e3e3e3e35b5b5b".toUTF8,
  "4ee3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e311e3e3e31ee3e3e3e3e3e302e3e30ae3e3e3e3e3e3e311e31ee3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e31515e3e3e31ce31ee3e3e3e3e3e3e3e31ae329e3e3e315e35400e3e3e3e31ce3e31e15e358e358e35c5ce3e3e3bee3bee3e35a5aafe3e35a29e3e3e3e3e3e3e3e3e3e3e3e36058e3e3e3e3e3e31c1c118401e3e3011ce3e3e3e3e35c1e1e1e1515e31ee3e3e3e3e3e3bbe3e37f58e3e31c1c8401e301e3e3e3935c1e1e15e3e3e3e3e3e3e3e3e333e3e3492de35049e3e3e333e32de35c49e3e3e357e32de35a49e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e358e3e3e3e3e349e31ce3e3e33be330e3e3e3e3e3e31158e3e3e31ce3e3195ee330e3e3e3e3e3e3e358e3e3021ce3e3e35e0430e3e3e3e3e3e3e311e319e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e32d2de3e3e333e336e3e3e3e3e3e3e3e31ae340e3e3e32de32200e3e3e3e32de3e3322de357e357e35b5be3e3e361e361e3e3616161e3e36140e3e3e3e3e3e3e3e3e3e3e3e36133e3e3e3e3e3e32d2d116101e3e3012de3e3e3e3e33e3232322d2de319e3e3e3e3e3e3a5e3e35757e3e3572dad01e301e3e3e35b5b5b322d".toUTF8,
  "4fe3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e312e3e3e317e3e3e3e3e3e303e3e304e3e3e3e3e3e3e312e317e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e32d2de3e3e333e335e3e3e3e3e3e3e3e31be33fe3e3e32de32000e3e3e3e32ee3e3302de357e357e35a5ae3e3e360e360e3e3606060e3e3603fe3e3e3e3e3e3e3e3e3e3e3e36034e3e3e3e3e3e32e2e126001e3e3012ee3e3e3e3e33a3030302d2de317e3e3e3e3e3e3a2e3e35757e3e3572eab01e301e3e3e35a5a5a302de3e3e3e3e3e3e3e3e359e3e34b1de33c32e3e3e359e31de35d32e3e3e359e31de35d32e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e334e3e3e3e3e34be32ee3e3e353e34be3e3e3e3e3e31234e3e3e32ee3e31f5fe34be3e3e3e3e3e3e357e3e3032ee3e3e35b0d4be3e3e3e3e3e3e312e31fe3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e31616e3e3e31de31fe3e3e3e3e3e3e3e31be32ae3e3e316e35600e3e3e3e31de3e31f16e359e359e35f5fe3e3e3c1e3c1e3e35b5bb0e3e35b2ae3e3e3e3e3e3e3e3e3e3e3e36159e3e3e3e3e3e31d1d128a01e3e3011de3e3e3e3e35f1f1f1f1616e31fe3e3e3e3e3e3bde3e38059e3e31d1d8c01e301e3e3e39c5f1f1f16".toUTF8,
  "5de3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e30ee3e3e3e3e3e3e3e35ae3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e30ee3e3e3e3e3e3e3e3b5e3e3e3e3e3e3e3".toUTF8,
  "72e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e31ce3e3e31ee3e3e3e3e3e315e3e31ee3e3e3e3e3e3e31ce354e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e31e1ee3e3e35ae35ce3e3e3e3e3e3e3e358e384e3e3e31ee3540ae3e3e3e35ae3e35c1ee3a7e3a7e3b393e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e31ce3e3e321e3e3e3e3e3e315e3e317e3e3e3e3e3e3e31ce321e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e35a5ae3e3e3a2e3b5e3e3e3e3e3e3e3e358e364e3e3e35ae35e0ae3e3e3e35ae3e35d5ae3a2e3a2e3b6b6".toUTF8,
  "65e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e300e3e3e3e3e3e3e3e365e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e300e3e3e3e3e3e3e3e365e3e3e3e3e3e3e3".toUTF8,
  "73e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e335e3e3e320e3e3e3e3e3e32fe3e320e3e3e3e3e3e3e337e35ce3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e35a5ae3e3e3a7e35ce3e3e3e3e3e3e3e358e3abe3e3e35ae35c0be3e3e3e3a7e3e35c5ae3a7e3a7e3955ce3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e335e3e3e321e3e3e3e3e3e32fe3e321e3e3e3e3e3e3e337e35ee3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3b5b5e3e3e3bce3b6e3e3e3e3e3e3e3e358e3c0e3e3e3b5e35e0be3e3e3e3bce3e3b6b5e3bce3bce3b8b8".toUTF8,
  "6ae3e3e3e3e3e3e3e31ce3e31e15e31e1ee3e3e327e315e31e1ee3e3e31ce315e3541e5ae3e31ee358e31c5454e3e3e3e31e1ee3e3e35ae35ae3e35c5c1e1ee360e35a5c5ce3e360e3e35a5ae3588484e35c5c1ee35400e3e3a7e35ae3935c1ee3a7e3a7845c5ce35ae33550e3e3e35ae33ae3e3e3e31ce3e32515e32117e3e3e327e315e32c17e3e3e31ce315e3211764e3e325e358e31c5e21e3e3e3e33535e3e3e335e360e3e33c643535e360e3606564e3e3bce3e3a235e358c064e3b53c35e35e00e3e3a2e335e3b73c35e3a2e3a2bcb6b6".toUTF8,
  "5ee3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e310e3e3e3e3e3e3e3e3b5e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e310e3e3e3e3e3e3e3e35be3e3e3e3e3e3e3".toUTF8,
  "74e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e336e3e3e321e3e3e3e3e3e331e3e321e3e3e3e3e3e3e338e35de3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3b5b5e3e3e3bce3b5e3e3e3e3e3e3e3e359e3bfe3e3e3b5e35d0ce3e3e3e3bce3e3b5b5e3bce3bce3b5b5e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e336e3e3e322e3e3e3e3e3e331e3e322e3e3e3e3e3e3e338e35fe3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e35b5be3e3e3a9e35fe3e3e3e3e3e3e3e359e3ade3e3e35be35f0ce3e3e3e3a9e3e35f5be3a9e3a9e39d5f".toUTF8,
  "71e3e3e3e3e3e3e3e324e3e32308e3200ee3e3e333e308e3200ee3e3e346e308e3200e62e3e323e346e3245c20e3e3e3e32f2fe3e3e348e337e3e350392f2fe358e3375c39e3e360e3e35848e333ab41e35a502fe35c00e3e37fe348e393502fe358e358a75c5ce364e34a51e3e3e348e352e3e3e3e324e3e32308e32210e3e3e333e308e32210e3e3e346e308e3221063e3e323e346e3245f22e3e3e3e33131e3e3e34ae338e3e3533d3131e359e3385f3de3e361e3e3594ae333ad42e35b5331e35f00e3e380e34ae39c5331e359e359a95f5f".toUTF8,
  "6ae3e3e3e3e3e3e3e311e3e30a02e31e0ae3e3e31ae302e31e0ae3e3e311e302e31e0a5ae3e30ae31ae311541ee3e3e3e31515e3e3e31ce31ce3e31e1e1515e358e31c5c1ee3e360e3e31c1ce31a8429e31e1e15e35400e3e37fe31ce3931e15e358e3585a5c5ce349e32d49e3e3e31ce330e3e3e3e311e3e30b02e31904e3e3e31ae302e32204e3e3e311e302e3190461e3e30be31ae3112219e3e3e3e32d2de3e3e32de333e3e332362d2de333e3333e36e3e361e3e3572de31a6140e35b322de32200e3e357e32de35b322de357e357a55b5b".toUTF8,
  "75e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e31de3e3e321e3e3e3e3e3e316e3e319e3e3e3e3e3e3e31de321e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e35b5be3e3e3a5e3b5e3e3e3e3e3e3e3e359e364e3e3e35be35d0de3e3e3e35be3e35e5be3a5e3a5e3b5b5e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e31de3e3e31fe3e3e3e3e3e316e3e31fe3e3e3e3e3e3e31de356e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e31f1fe3e3e35be35fe3e3e3e3e3e3e3e359e38ae3e3e31fe3560de3e3e3e35be3e35f1fe3a9e3a9e3ba9c".toUTF8,
  "6ce3e3e3e3e3e3e3e31de3e32616e32119e3e3e328e316e32b19e3e3e31de316e3211964e3e326e359e31d5d21e3e3e3e33636e3e3e336e361e3e33b643636e361e3616564e3e3bce3e3a536e359bf64e3b53b36e35d00e3e3a5e336e3b53b36e3a5e3a5bcb5b5e35be35b3ee3e3e336e353e3e3e3e31de3e31f16e31f1fe3e3e328e316e31f1fe3e3e31de316e3561f5be3e31fe359e31d5656e3e3e3e31f1fe3e3e35be35be3e35f5f1f1fe361e35b5f5fe3e361e3e35b5be3598a8ae35f5f1fe35600e3e3a9e35be39c5f1fe3a9e3a98a5f5f".toUTF8,
  "6ce3e3e3e3e3e3e3e312e3e30c03e31704e3e3e31be303e32004e3e3e312e303e3170460e3e30ce31be3122017e3e3e3e32d2de3e3e32ee333e3e330352d2de334e3333a35e3e360e3e3572ee31b603fe35a302de32000e3e357e32ee35a302de357e357a25a5ae34be31d32e3e3e32ee34be3e3e3e312e3e30d03e31f0de3e3e31be303e31f0de3e3e312e303e31f0d5be3e30de31be312561fe3e3e3e31616e3e3e31de31de3e31f1f1616e359e31d5f1fe3e361e3e31d1de31b8a2ae31f1f16e35600e3e380e31de39c1f16e359e3595b5f5f".toUTF8,
  "5de3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e317e3e3e3e3e3e3e3e35ae3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e317e3e3e3e3e3e3e3e3b5".toUTF8,
  "90e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e31ce3e3e354e3e3e3e3e3e315e3e31ee3e3e3e3e3e3e31ce354e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e31e1ee3e3e35ae35ce3e3e3e3e3e3e3e358e384e3e3e31ee35401e3e3e3e35ae3e35c1ee3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e31ce3e3e321e3e3e3e3e3e315e3e317e3e3e3e3e3e3e31ce321e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e35a5ae3e3e3a2e3b5e3e3e3e3e3e3e3e358e364e3e3e35ae35e01e3e3e3e35ae3e35d5a".toUTF8,
  "98e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e300e3e3e3e3e3e3e3e3c5e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e300e3e3e3e3e3e3e3e3c6".toUTF8,
  "8d0ae3151ee31ce31c29e31e1e1e1e1e1ee31ce34ce31e545454e358e35ae31e5c54545a1c5c5ce360e35a54545a5a1e5c1e5ca7a784845a5a5c5c5c5c5c5cbebe84845c5ce3a7605a845a84e36084845c5c5c5ce35400cea7a7ab84b3935c5c0b5a5a5a5ce3a2155a173ae31ce33529e33b391e212b20e31ce34ce31e215520e358e35ae31e5e5d206e373b39e360e35a655da235b53c3939a2a2bc5abc60b6b65d653939bc60c0606565e3a2bfbcbca75ae360c36db6b55d39e36500a2bca7c05ab8b75d39".toUTF8,
  "5ee3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e319e3e3e3e3e3e3e3e3b5e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e319e3e3e3e3e3e3e3e35b".toUTF8,
  "8de3e3e3e3e3e3e3e311e3e30a02e31e0ae3e3e31ae302e3540ae3e3e311e302e31e0a5ae3e30ae31ae311541ee3e3e3e31515e3e3e31ce31ce3e31e1e1515e358e31c5c1ee3e360e3e31c1ce3018401e31e1e15e30100e3e37fe31ce3931e15e349e32d49e3e3e31ce330e3e3e3e311e3e30b02e31904e3e3e31ae302e32204e3e3e311e302e3190461e3e30be31ae3112219e3e3e3e32d2de3e3e32de333e3e332362d2de333e3333e36e3e361e3e3572de3016101e35b322de30100e3e357e32de35b322d".toUTF8,
  "91e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e31de3e3e321e3e3e3e3e3e316e3e319e3e3e3e3e3e3e31de321e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e35b5be3e3e3a5e3b5e3e3e3e3e3e3e3e359e364e3e3e35be35d01e3e3e3e35be3e35e5be3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e31de3e3e356e3e3e3e3e3e316e3e31fe3e3e3e3e3e3e31de356e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e31f1fe3e3e35be35fe3e3e3e3e3e3e3e359e38ae3e3e31fe35601e3e3e3e35be3e35f1f".toUTF8,
  "8e0ce31619e31de3362ae33b3d1f212c22e31de34de31f215522e359e35be31f5d5e226f383c3de361e35b655ea536b53b3d3da5a5bc5bbc61b5b55e653d3dbc61bf616565e3a5c0bcbca95be361c36fb5b65e3de36500a5bca9bf5bb5b65e3d0d5ba55b3ee35b165b1f5fe31de31d2ae31f1f1f1f1f1fe31de34de31f565656e359e35be31f5f56565b1d5f5fe361e35b56565b5b1f5f1f5fa9a98a8a5b5b5f5f5f5f5f5fc1c18a8a5f5fe3a9615b8a5b8ae3618a8a5f5f5f5fe35600cfa9a9ad8aba9c5f5f".toUTF8,
  "8ee3e3e3e3e3e3e3e312e3e30c03e31704e3e3e31be303e32004e3e3e312e303e3170460e3e30ce31be3122017e3e3e3e32d2de3e3e32ee333e3e330352d2de334e3333a35e3e360e3e3572ee3016001e35a302de30100e3e357e32ee35a302de34be31d32e3e3e32ee34be3e3e3e312e3e30d03e31f0de3e3e31be303e3560de3e3e312e303e31f0d5be3e30de31be312561fe3e3e3e31616e3e3e31de31de3e31f1f1616e359e31d5f1fe3e361e3e31d1de3018a01e31f1f16e30100e3e380e31de39c1f16".toUTF8,
  "b4e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e320e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e320".toUTF8,
  "b1e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e35ae3e3e35ce3e3e3e3e3e31ee3e35ce3e3e3e3e3e3e35ae35ce3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e39393e3e3e3abe393e3e3e3e3e3e3e3e3a7e384e3e3e393e35c1ee3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e35ae3e3e35de3e3e3e3e3e31ee3e320e3e3e3e3e3e3e35ae35de3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e35a5ae3e3e3a8e3b5e3e3e3e3e3e3e3e3a7e3b1e3e3e35ae3b61e".toUTF8,
  "b6e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e321e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e321".toUTF8,
  "afe3e3e3e3e3e3e3e31ce3e31e15e3541ee3e3e358e315e3541ee3e3e31ce315e35c1e84e3e31ee358e31c5c54e3e3e3e31e1ee3e3e35ae35ae3e35c5c1e1ee3a7e35a5c5ce3e3bee3e3865ae3588484e3935c1ee35401e35ae35a5ae3e3e35ae35ae3e3e3e31ce3e34915e32117e3e3e358e315e35e17e3e3e31ce315e3211788e3e349e358e31c5e21e3e3e3e35a5ae3e3e35ae3a2e3e35db55a5ae3a2e3a2b6b5e3e3bce3e3a25ae358c064e3b55d5ae35e01".toUTF8,
  "b8e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e322e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e322".toUTF8,
  "8d0ae3020ae311e31c11e31e0a021e1e0ae311e31ae3021e540ae31ae311e3025c1e0a5a1c1e0ae31ae311541e1c1c1e1e151558585a1c5a1c5c5c1e1e15156058841c5c1ee358605a5a1c1ce30184015c1e1e15e301000b495a2d49e3a2021c0430e311e32d11e3320b02191904e311e31ae302192204e31ae311e3022219046133360be31ae3112219572d5b322d2d5733a52da5335b3e32362d2d613361333e36e35761a5a5572de30161015b5b322de30100".toUTF8,
  "b2e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e35be3e3e35ee3e3e3e3e3e31fe3e322e3e3e3e3e3e3e35be35ee3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e35b5be3e3e3aae3b7e3e3e3e3e3e3e3e3a9e3b2e3e3e35be3b61fe3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e35be3e3e35fe3e3e3e3e3e31fe3e35fe3e3e3e3e3e3e35be35fe3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e39c9ce3e3e3ade39ce3e3e3e3e3e3e3e3a9e38ce3e3e39ce35f1f".toUTF8,
  "b0e3e3e3e3e3e3e3e31de3e34b16e32119e3e3e359e316e35d19e3e3e31de316e3211989e3e34be359e31d5d21e3e3e3e35b5be3e3e35be3a5e3e35eb55b5be3a5e3a5b5b5e3e3bce3e3a55be359bf64e3b55e5be35d01e35be35b5be3e3e35be35be3e3e3e31de3e31f16e3561fe3e3e359e316e3561fe3e3e31de316e35f1f8ce3e31fe359e31d5f56e3e3e3e31f1fe3e3e35be35be3e35f5f1f1fe3a9e35b5f5fe3e3c1e3e38b5be3598c8ae39c5f1fe35601".toUTF8,
  "8e0ce30304e312e32e12e3300c03171704e312e31be303172004e31be312e3032017046033350ce31be3122017572e5a302d2d5734a22ea2335a3a30352d2d603460333a35e35760a2a2572ee30160015a5a302de301000d4ba51d32e35b032e0d4be312e31d12e31f0d031f1f0de312e31be3031f560de31be312e3035f1f0d5b1d1f0de31be312561f1d1d1f1f161659595b1d5b1d5f5f1f1f161661598a1d5f1fe359615b5b1d1de3018a015f1f1f16e30100".toUTF8,
  "c7e3e3e3e3e3e3e3e364e3e36564e35d5de3e3e36be364e35d5de3e3e387e364e39e5dc2e3e365e3bce3649e96e3e3e3e3b5b5e3e3e3bfe3bfe3e3b5b5b5b5e3c3e3e3e3e3e3e3e364e3e36664e35e5ee3e3e36be364e35e5ee3e3e387e364e39f5ec4e3e366e3bce3649f99e3e3e3e3b7b7e3e3e3c0e3c0e3e3b8b8b7b7".toUTF8,
  "c2e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e335e3e3e35ce3e3e3e3e3e335e3e320e3e3e3e3e3e3e360e35ce3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e35a5ae3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e335e3e3e321e3e3e3e3e3e335e3e321e3e3e3e3e3e3e360e35ee3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3b5b5".toUTF8,
  "c4e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e336e3e3e321e3e3e3e3e3e336e3e321e3e3e3e3e3e3e361e35de3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3b5b5e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e336e3e3e35fe3e3e3e3e3e336e3e322e3e3e3e3e3e3e361e35fe3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e35b5b".toUTF8,
  "cae3e3e3e3e3e3e3e324e3e32308e3200ee3e3e333e308e35c0ee3e3e346e308e3200e62e3e323e346e3245c20e3e3e3e32f2fe3e3e348e337e3e350392f2fe364e3e3e3e3e3e3e324e3e32308e32210e3e3e333e308e35f10e3e3e346e308e3221063e3e323e346e3245f22e3e3e3e33131e3e3e34ae338e3e3533d3131".toUTF8,
  "c5e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3".toUTF8,
  "afe3e3e3e3e3e3e3e35ae3e35c1ee35454e3e3e360e31ee35454e3e3e35ae31ee35c5484e3e35ce3a7e35a5c5ce3e3e3e35c5ce385e3e3e3e3e3e3e35ae3e3501ee35d20e3e3e360e31ee36520e3e3e35ae31ee35d20bfe3e350e3a7e35ab65de3e3e3e35a5a".toUTF8,
  "c6e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3".toUTF8,
  "cc1ee3151ee31ce35a1ce35c1e1554541ee31ce358e31554541ee358e31ce3155c541e845a5c1ee358e31c5c545a5a5c5c1e1e255ae31517e31ce3351ce33c2515212117e31ce358e315215e17e358e31ce3155e211764606425e358e31c5e21a235b53c3535".toUTF8,
  "b0e3e3e3e3e3e3e3e35be3e3531fe35e22e3e3e361e31fe36522e3e3e35be31fe35e22c0e3e353e3a9e35bb65ee3e3e3e35b5be38ae3e3e3e3e3e3e35be3e35f1fe35656e3e3e361e31fe35656e3e3e35be31fe35f568ce3e35fe3a9e35b5f5fe3e3e3e35f5f".toUTF8,
  "cd26e31619e31de3361de33b2616212119e31de359e316215d19e359e31de3165d211964616426e359e31d5d21a536b53b36361f5be3161fe31de35b1de35f1f1656561fe31de359e31656561fe359e31de3165f561f8a5b5f1fe359e31d5f565b5b5f5f1f1f".toUTF8,
  "c3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3a2e3e3e320e3e3e3e3e3e35ae3e320e3e3e3e3e3e3e3a2e35ce3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3a2e3e3e35ee3e3e3e3e3e35ae3e321e3e3e3e3e3e3e3a2e35e".toUTF8,
  "dee3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e337e3e3e35ce3e3e3e3e3e32fe3e320e3e3e3e3e3e3e337e35ce3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e337e3e3e35ee3e3e3e3e3e32fe3e321e3e3e3e3e3e3e337e35e".toUTF8,
  "c3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3a5e3e3e35de3e3e3e3e3e35be3e321e3e3e3e3e3e3e3a5e35de3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3a5e3e3e322e3e3e3e3e3e35be3e322e3e3e3e3e3e3e3a5e35f".toUTF8,
  "dfe3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e338e3e3e35de3e3e3e3e3e331e3e321e3e3e3e3e3e3e338e35de3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e338e3e3e35fe3e3e3e3e3e331e3e322e3e3e3e3e3e3e338e35f".toUTF8,
  "dce3e3e3e3e3e3e3e333e3e3302de32017e3e3e333e32de35c17e3e3e357e32de32017a8e3e330e357e3335c20e3bce3e3e3e3e3e3e333e3e3322de32219e3e3e333e32de32219e3e3e357e32de32219aae3e332e357e3335f22".toUTF8,
  "dde3e3e3e3e3e3e3e333e3e3302de32017e3e3e333e32de32017e3e3e357e32de32017a8e3e330e357e3335c20e3bce3e3e3e3e3e3e333e3e3322de32219e3e3e333e32de35f19e3e3e357e32de32219aae3e332e357e3335f22".toUTF8,
  "e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3a7e3e3e35ce3e3e3e3e3e35ae3e35ce3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3a7e3e3e3b6e3e3e3e3e3e35ae3e35de3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3a7e3e3e35ce3e3e3e3e3e339e3e35ce3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3a7e3e3e3b6e3e3e3e3e3e339e3e35de3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3bce3e3e35de3e3e3e3e3e3b5e3e35de3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3bce3e3e399e3e3e3e3e3e3b5e3e35ee3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e337e3e3502fe35c20e3e3e358e32fe35c20e3e3e358e32fe35c20abe3e350e3bfe3e3e3e3e3e3e337e3e3512fe35e21e3e3e358e32fe39921e3e3e358e32fe35e21c0e3e351".toUTF8,
  "e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3bce3e3e396e3e3e3e3e3e3b5e3e35de3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3bce3e3e35ee3e3e3e3e3e3b5e3e35ee3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e360e3e33a35e35c20e3e3e360e335e35c20e3e3e3a2e335e35c20abe3e33ae3bfe3e3e3e3e3e3e360e3e33c35e35e21e3e3e360e335e35e21e3e3e3a2e335e35e21c0e3e33c".toUTF8,
  "e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3a9e3e3e3b6e3e3e3e3e3e35be3e35ee3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3a9e3e3e35fe3e3e3e3e3e35be3e35fe3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3a9e3e3e3b6e3e3e3e3e3e33de3e35ee3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3a9e3e3e35fe3e3e3e3e3e33de3e35fe3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e338e3e35231e35d21e3e3e359e331e39621e3e3e359e331e35d21bfe3e352e3c0e3e3e3e3e3e3e338e3e35331e35f22e3e3e359e331e35f22e3e3e359e331e35f22ade3e353".toUTF8,
  "e3e3e3e3e3e3e3e3e361e3e33b36e35d21e3e3e361e336e35d21e3e3e3a5e336e35d21bfe3e33be3c0e3e3e3e3e3e3e361e3e33e36e35f22e3e3e361e336e35f22e3e3e3a5e336e35f22ade3e33e".toUTF8,
  "e330e32d17e357e3a233e35a302d202017e357e333e32d205c17e357e357e32d952017a8a25a3032bce32d19e357e3a533e35b322d222219e357e333e32d225f19e357e357e32d9d2219aaa55b32".toUTF8,
  "e330e32d17e357e3a233e35a302d202017e357e333e32d205c17e357e357e32d952017a8a25a3032bce32d19e357e3a533e35b322d222219e357e333e32d225f19e357e357e32d9d2219aaa55b32".toUTF8,
  "e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3bfe3e3e390e3e3e3e3e3e365e3e390e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3bfe3e3e3c6e3e3e3e3e3e365e3e365".toUTF8,
  "e3e3e3e3e3e3e3e3e360e3e35c39e35c5ce3e3e360e339e35c5ce3e3e3a7e339e35c5ce3e3e3e3e3e3e3e360e3e35d39e3655de3e3e360e339e3c65de3e3e3a7e339e3b65d".toUTF8,
  "e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3c0e3e3e3c5e3e3e3e3e3e365e3e365e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3c0e3e3e391e3e3e3e3e3e365e3e391".toUTF8,
  "e33ae33520e3a2e3a760e35c3a355c5c20e3a2e360e3355c5c20e3a2e3a2e335955c203ce33521e3a2e3bc60e3b63c355e5e21e3a2e360e3355e9121e3a2e3a2e335b85e21".toUTF8,
  "e3e3e3e3e3e3e3e3e361e3e35e3de3655ee3e3e361e33de3c55ee3e3e3a9e33de3b65ee3e3e3e3e3e3e3e361e3e35f3de35f5fe3e3e361e33de35f5fe3e3e3a9e33de35f5f".toUTF8,
  "e33be33621e3a5e3bc61e3b53b365d5d21e3a5e361e3365d9021e3a5e3a5e336b45d213ee33622e3a5e3a961e35f3e365f5f22e3a5e361e3365f5f22e3a5e3a5e3369d5f22".toUTF8,
  "e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3a7e3e3e35ce3e3e3e3e3e35ae3e35ce3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3a7e3e3e3b6e3e3e3e3e3e35ae3e35d".toUTF8,
  "e3e3e3e3e3e3e3e3e3bfe3e3b565e39090e3e3e3bfe365e39090e3e3e3bfe365e39490e3e3e3e3e3e3e3e3bfe3e36565e36565e3e3e3bfe365e36565e3e3e3bfe365e3c665".toUTF8,
  "e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3bce3e3e396e3e3e3e3e3e3b5e3e35de3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3bce3e3e35ee3e3e3e3e3e3b5e3e35e".toUTF8,
  "e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3bce3e3e35de3e3e3e3e3e3b5e3e35de3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3bce3e3e399e3e3e3e3e3e3b5e3e35e".toUTF8,
  "e3e3e3e3e3e3e3e3e3a2e3e35a5ae35c20e3e3e3a2e35ae35c20e3e3e3a2e35ae39520e3e3e3e3e3e3e3e3a2e3e35d5ae35e21e3e3e3a2e35ae35e21e3e3e3a2e35ae39a21".toUTF8,
  "e3e3e3e3e3e3e3e3e337e3e3502fe35c20e3e3e358e32fe35c20e3e3e358e32fe35c20e3e3e3e3e3e3e3e337e3e3512fe35e21e3e3e358e32fe39921e3e3e358e32fe35e21".toUTF8,
  "e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3".toUTF8,
  "e31ee31e54e35ae35a5ae35c5c1e545454e35ae360e301545401e3a7e35ae3015c540139e31e20e35ae35a5ae35d391e5d5d20e35ae360e3015d6501e3a7e35ae301b65d01".toUTF8,
  "e3e3e3e3e3e3e3e3e3c0e3e36565e36565e3e3e3c0e365e36565e3e3e3c0e365e3c565e3e3e3e3e3e3e3e3c0e3e3b865e39191e3e3e3c0e365e39191e3e3e3c0e365e39b91".toUTF8,
  "e343e3432be364e3bf64e3b5434390902be364e367e301909001e3a3e364e30194900144e3432ce364e3c064e3b8444391912ce364e367e301919101e3a3e364e3019b9101".toUTF8,
  "e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3a9e3e3e3b6e3e3e3e3e3e35be3e35ee3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3a9e3e3e35fe3e3e3e3e3e35be3e35f".toUTF8,
  "e3e3e3e3e3e3e3e3e3a5e3e35e5be35d21e3e3e3a5e35be35d21e3e3e3a5e35be39721e3e3e3e3e3e3e3e3a5e3e35b5be35f22e3e3e3a5e35be35f22e3e3e3a5e35be39d22".toUTF8,
  "e3e3e3e3e3e3e3e3e338e3e35231e35d21e3e3e359e331e39621e3e3e359e331e35d21e3e3e3e3e3e3e3e338e3e35331e35f22e3e3e359e331e35f22e3e3e359e331e35f22".toUTF8,
  "e330e32d17e357e3a233e35a302d202017e357e333e32d205c17e357e357e32d95201732e32d19e357e3a533e35b322d222219e357e333e32d225f19e357e357e32d9d2219".toUTF8,
  "e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3".toUTF8,
  "e33de31f22e35be35b5be35e3d1f5e5e22e35be361e3015e6501e3a9e35be301b65e011fe31f56e35be35b5be35f5f1f565656e35be361e301565601e3a9e35be3015f5601".toUTF8,
  "000002000005050005000a0a00000a00001101000015000100001a1a1c011e001e01000003000006050006000d0c00000d00001201000016000100001b1a1d011f001f0100".toUTF8,
  "e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3abe3e3e3b3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3abe3e3e3e0e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3bfe3e3e3b4e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3bfe3e3e3b6e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3a8e3e3955ae39595e3e3e3a8e35ae39595e3e3e3e3e3e3e3e3a8e3e3975ae3b697e3e3e3a8e35ae3b697".toUTF8,
  "e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3c0e3e3e3b6e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3c0e3e3e3b8e3".toUTF8,
  "e350e32f20e358e3a737e35c502f5c5c20e358e358e32f5c5c2051e32f21e358e3bc37e3b6512f5e5e21e358e358e32f5e9921".toUTF8,
  "e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3ade3e3e3e2e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3ade3e3e3bae3".toUTF8,
  "e3e3e3e3e3e3e3e3e3aae3e39a5be3b69ae3e3e3aae35be3b69ae3e3e3e3e3e3e3e3aae3e39d5be39d9de3e3e3aae35be39d9d".toUTF8,
  "e352e33121e359e3bc38e3b552315d5d21e359e359e3315d962153e33122e359e3a938e35f53315f5f22e359e359e3315f5f22".toUTF8,
  "04305a2d17a25760a2335a5a302d202017a257be335a2d205c17325b2d19a55761a5335b5b322d222219a557c1335b2d225f19".toUTF8,
  "e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3".toUTF8,
  "e35ce35a5ce3a7e3aba7e3935c5ab35c5c5de35a5de3a7e3bfa7e3b65d5ab6b65d".toUTF8,
  "e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3".toUTF8,
  "e35ce35a5ce3a7e3aba7e35c5c5a955c5c5de35a5de3a7e3bfa7e3b65d5ab6b65d".toUTF8,
  "e3e3e3e3e3e3e3e3e3bce3e3b5b5e3965de3e3e3e3e3e3e3e3bce3e3b6b5e3995e".toUTF8,
  "e35ee35b5ee3a9e3c0a9e3b75e5bb6b65e5fe35b5fe3a9e3ada9e39c5f5bba5f5f".toUTF8,
  "e35ee35b5ee3a9e3c0a9e3b65e5bb6b65e5fe35b5fe3a9e3ada9e35f5f5b9d5f5f".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e365e365c566e365c6".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e365e365af65e365c6".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e365e3645d66e3645e".toUTF8,
  "e365e3645d65e3645e".toUTF8,
  "e365e365c566e365b0".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e365e3645d66e3645e".toUTF8,
  "e343e3432b44e3432c".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "0e5d5a65905db56565".toUTF8,
  "0e505a395c5db5395d".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "0e505a2f2051b52f21".toUTF8,
  "e350e32f2051e32f21".toUTF8,
  "0a1e1e151e495a1517".toUTF8,
  "105eb565655e5b6591".toUTF8,
  "0f6565010165650101".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "0f4365010144650101".toUTF8,
  "0b3a5a2f203cb52f21".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "105eb53d5e535b3d5f".toUTF8,
  "1052b53121535b3122".toUTF8,
  "e352e3312153e33122".toUTF8,
  "0c3bb531213e5b3122".toUTF8,
  "04305a2d17325b2d19".toUTF8,
  "04305a2d17325b2d19".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "0d4b5b16191f1f161f".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e394e3b59496e3b5c5".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e395e35a9597e35a97".toUTF8,
  "e35ce35a5c5de35a5d".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "175a5a5a205db55a21".toUTF8,
  "0e505a2f2051b52f21".toUTF8,
  "e399e3b8c69be3b89b".toUTF8,
  "1898c5010198c60101".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "0f4365010144650101".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e3e3e3e3e3e3e3e3e3".toUTF8,
  "e39ae35b9a9de35b9d".toUTF8,
  "e35ee35b5e5fe35b5f".toUTF8,
  "195eb55b215b5b5b22".toUTF8,
  "1052b53121535b3122".toUTF8,
  "04305a2d17325b2d19".toUTF8,
  "e3e3e3".toUTF8,
  "e3e3e3".toUTF8,
  "e3b3b4".toUTF8,
  "e3e3e3".toUTF8,
  "e3e3e3".toUTF8,
  "e3b5b6".toUTF8,
  "209597".toUTF8,
  "e3e3e3".toUTF8,
  "e3b7b8".toUTF8,
  "21b5b6".toUTF8,
  "e3b9ba".toUTF8,
  "229a9d".toUTF8,
  "e3c5c6".toUTF8,
  "e36566".toUTF8,
  "216565".toUTF8,
  "216566".toUTF8,
  "209496".toUTF8,
  "229999".toUTF8,
  "189898".toUTF8,
  "e3e3e3".toUTF8,
  "e3b3ac".toUTF8,
  "e3e3e3".toUTF8,
  "e3b5c5".toUTF8,
  "e3e3e3".toUTF8,
  "e3b6b6".toUTF8,
  "e3c5c5".toUTF8,
  "1e5c5c".toUTF8,
  "e3e3e3".toUTF8,
  "e3e3e3".toUTF8,
  "e3b6b6".toUTF8,
  "2bc565".toUTF8,
  "2bb565".toUTF8,
  "1e5c50".toUTF8,
  "e3c6c6".toUTF8,
  "2c65c6".toUTF8,
  "e3c6b8".toUTF8,
  "2c65b8".toUTF8,
  "e3aeba".toUTF8,
  "1f5f5f".toUTF8,
  "1f535f".toUTF8
]
def nibble (b : UInt8) : Nat := if b.toNat ≤ 57 then b.toNat - 48 else b.toNat - 87
def decodeWitness (a : Array ByteArray) (i pos : Nat) : Fin 227 :=
  let b := a[i]!
  ⟨(16 * nibble b[2*pos]! + nibble b[2*pos+1]!) % 227, Nat.mod_lt _ (by decide)⟩
def witnessed (r : Row) (w : Fin 227) : Prop := good r ∨ rowLe (cert w) (cached (floorEmpty r))
instance (r : Row) (w : Fin 227) : Decidable (witnessed r w) := by unfold witnessed; infer_instance
theorem witness_sound {r : Row} {w : Fin 227} (h : witnessed r w) : Covered r := by
  cases h with
  | inl g => exact Or.inl g
  | inr h =>
    apply Or.inr
    exact List.any_eq_true.mpr ⟨w, mem_indices w, decide_eq_true h⟩

theorem right_le (a b : Score) : sle b (smax a b) := by cases a <;> cases b <;> simp [sle,smax] <;> omega
theorem term_le_evalTerms (r : Inputs) (t : Term) (xs : List Term) (h : t ∈ xs) :
    sle (evalTerm r t) (evalTerms r xs) := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    cases h with
    | inl he =>
      subst t
      exact left_le _ _
    | inr hm =>
      exact sle_trans (ih hm) (right_le _ _)
def fastCoord (ts : Array (List Term)) (r : Inputs) (w : Fin 227) (i : Fin 24) : Prop :=
  (i = 0 ∧ sle (cert w i) (some 0)) ∨
    ((ts[i.val]!).any (fun t => decide (sle (cert w i) (evalTerm r t)))) = true
instance (ts : Array (List Term)) (r : Inputs) (w : Fin 227) (i : Fin 24) :
    Decidable (fastCoord ts r w i) := by unfold fastCoord; infer_instance
theorem fastCoord_sound {ts : Array (List Term)} {r : Inputs} {w : Fin 227} {i : Fin 24}
    (h : fastCoord ts r w i) : sle (cert w i) (floorEmpty (evalRow ts r) i) := by
  cases h with
  | inl h =>
    obtain ⟨hi,hz⟩ := h
    subst i
    simp only [floorEmpty,if_pos rfl]
    exact sle_trans hz (left_le _ _)
  | inr h =>
    obtain ⟨t,ht,hs⟩ := List.any_eq_true.mp h
    have hh := sle_trans (of_decide_eq_true hs) (term_le_evalTerms r t _ ht)
    change sle (cert w i) (evalRow ts r i) at hh
    unfold floorEmpty
    split
    · exact sle_trans hh (right_le _ _)
    · exact hh
def fastWitnessed (ts : Array (List Term)) (r : Inputs) (w : Fin 227) : Prop :=
  good (evalRow ts r) ∨ (List.finRange 24).all (fun i => decide (fastCoord ts r w i)) = true
instance (ts : Array (List Term)) (r : Inputs) (w : Fin 227) :
    Decidable (fastWitnessed ts r w) := by unfold fastWitnessed; infer_instance
theorem fast_witness_sound {ts : Array (List Term)} {r : Inputs} {w : Fin 227}
    (h : fastWitnessed ts r w) : Covered (evalRow ts r) := by
  apply witness_sound (w := w)
  cases h with
  | inl g => exact Or.inl g
  | inr h =>
    apply Or.inr
    rw [cached_eq]
    intro i
    have hm : i.val < min 24 (List.finRange 24).length := by simp
    have hp : i ∈ (List.finRange 24).take 24 := List.mem_take_iff_getElem.mpr ⟨i.val, hm, by simp⟩
    exact fastCoord_sound (of_decide_eq_true (List.all_eq_true.mp h i (List.mem_of_mem_take hp)))

def parCheck (i : Fin 227) : Bool :=
  (indices.take (cutoff (parThresh i))).all (fun j => decide (fastWitnessed parTerms (inputs (cert i) (cert j) zero) (decodeWitness parWit i.val j.val)))
theorem par_check_all : indices.all parCheck = true := by native_decide
theorem parallel_checked (i j : Fin 227) : Covered (parallel (cert i) (cert j)) := by
  by_cases h : j.val < cutoff (parThresh i)
  · have hh := List.all_eq_true.mp par_check_all i (mem_indices i)
    exact fast_witness_sound (of_decide_eq_true (List.all_eq_true.mp hh j (mem_prefix j _ h)))
  · apply par_easy
    have hh := cutoff_valid (parThresh i) (by unfold parThresh; omega) j (by omega)
    unfold parThresh at hh
    omega
def introOffset (i j : Fin 227) : Nat := (indices.take j.val).foldl (fun n l => n + cutoff (introThresh i l)) 0
def introCheck (i : Fin 227) : Bool :=
  (indices.take (cutoff (52 - p0 i))).all (fun j =>
    let offset := introOffset i j
    (indices.take (cutoff (introThresh i j))).all (fun k => decide (fastWitnessed introTerms (inputs (cert i) (cert j) (cert k)) (decodeWitness introWit i.val (offset+k.val)))))
theorem intro_check_all : indices.all introCheck = true := by native_decide
theorem introduce_checked (i j k : Fin 227) : Covered (introduce (cert i) (cert j) (cert k)) := by
  by_cases hj : j.val < cutoff (52 - p0 i)
  · by_cases hk : k.val < cutoff (introThresh i j)
    · have h1 := List.all_eq_true.mp intro_check_all i (mem_indices i)
      have h2 := List.all_eq_true.mp h1 j (mem_prefix j _ hj)
      exact fast_witness_sound (of_decide_eq_true (List.all_eq_true.mp h2 k (mem_prefix k _ hk)))
    · apply intro_easy
      have hh := cutoff_valid (introThresh i j) (by unfold introThresh; omega) k (by omega)
      unfold introThresh at hh
      omega
  · apply intro_easy
    have hh := cutoff_valid (52 - p0 i) (by omega) j (by omega)
    omega

inductive Expr where
  | empty
  | par (a b : Expr)
  | intro (a b c : Expr)
def eval : Expr → Row
  | .empty => zero
  | .par a b => parallel (eval a) (eval b)
  | .intro a b c => introduce (eval a) (eval b) (eval c)
def admissible : Expr → Prop
  | .empty => nonnegative zero ∧ ¬ good zero
  | .par a b => (nonnegative (eval (.par a b)) ∧ ¬ good (eval (.par a b))) ∧ admissible a ∧ admissible b
  | .intro a b c => (nonnegative (eval (.intro a b c)) ∧ ¬ good (eval (.intro a b c))) ∧ admissible a ∧ admissible b ∧ admissible c
theorem dominates (e : Expr) (h : admissible e) : ∃ i : Fin 227, rowLe (cert i) (eval e) := by
  induction e with
  | empty => exact sound (rowLe_refl zero) h.1 h.2 base_checked
  | par a b ha hb =>
    obtain ⟨⟨h0,hn⟩,h1,h2⟩ := h
    obtain ⟨i,hi⟩ := ha h1
    obtain ⟨j,hj⟩ := hb h2
    exact sound (evalRow_mono (inputs_mono hi hj (rowLe_refl zero)) parTerms) h0 hn (parallel_checked i j)
  | intro a b c ha hb hc =>
    obtain ⟨⟨h0,hn⟩,h1,h2,h3⟩ := h
    obtain ⟨i,hi⟩ := ha h1
    obtain ⟨j,hj⟩ := hb h2
    obtain ⟨k,hk⟩ := hc h3
    exact sound (evalRow_mono (inputs_mono hi hj hk) introTerms) h0 hn (introduce_checked i j k)
theorem admissible_root_nonnegative (e : Expr) (h : admissible e) : rootOK (eval e) := by
  obtain ⟨i,hi⟩ := dominates e h
  exact sle_trans (roots_checked i) (root_mono hi)
#print axioms admissible_root_nonnegative
end ClusterFourLower
