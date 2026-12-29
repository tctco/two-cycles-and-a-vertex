import Std
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ClusterLower
abbrev Score := Option Int
abbrev Row := Fin 17 → Score
abbrev Inputs := Fin 3 → Row
abbrev Term := Int × List (Fin 3 × Fin 17)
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
def evalList (r : Inputs) : List (Fin 3 × Fin 17) → Score
  | [] => some 0
  | (i,j)::xs => sadd (r i j) (evalList r xs)
def evalTerm (r : Inputs) (t : Term) : Score := sadd (some t.1) (evalList r t.2)
def evalTerms (r : Inputs) : List Term → Score
  | [] => none
  | t::ts => smax (evalTerm r t) (evalTerms r ts)
theorem evalList_mono {a b : Inputs} (h : inputsLe a b) (l : List (Fin 3 × Fin 17)) : sle (evalList a l) (evalList b l) := by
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
  [(0, [(0, 4), (1, 4)])],
  [(0, [(0, 4), (1, 4)]), (0, [(0, 4), (1, 5)]), (0, [(0, 5), (1, 4)])],
  [(0, [(0, 4), (1, 4)]), (0, [(0, 4), (1, 5)]), (0, [(0, 4), (1, 6)]), (0, [(0, 5), (1, 4)]), (0, [(0, 5), (1, 5)]), (0, [(0, 6), (1, 4)])],
  [(0, [(0, 7), (1, 7)])],
  [(0, [(0, 7), (1, 7)]), (0, [(0, 7), (1, 8)]), (0, [(0, 8), (1, 7)])],
  [(0, [(0, 9), (1, 9)])],
  [(0, [(0, 9), (1, 9)]), (0, [(0, 9), (1, 10)]), (0, [(0, 10), (1, 9)])],
  [(0, [(0, 9), (1, 9)]), (0, [(0, 9), (1, 10)]), (0, [(0, 9), (1, 11)]), (0, [(0, 10), (1, 9)]), (0, [(0, 10), (1, 10)]), (0, [(0, 11), (1, 9)])],
  [(0, [(0, 12), (1, 12)])],
  [(0, [(0, 12), (1, 12)]), (0, [(0, 12), (1, 13)]), (0, [(0, 13), (1, 12)])],
  [(0, [(0, 14), (1, 14)])],
  [(0, [(0, 14), (1, 14)]), (0, [(0, 14), (1, 15)]), (0, [(0, 15), (1, 14)])],
  [(0, [(0, 16), (1, 16)])]
]
def introTerms : Array (List Term) := #[
  [(-13, [(0, 0), (1, 0), (2, 0)]), (15, [(0, 9), (1, 9), (2, 9)]), (15, [(0, 9), (1, 9), (2, 10)]), (15, [(0, 9), (1, 9), (2, 11)]), (15, [(0, 9), (1, 10), (2, 9)]), (15, [(0, 9), (1, 10), (2, 10)]), (15, [(0, 9), (1, 11), (2, 9)]), (15, [(0, 10), (1, 9), (2, 9)]), (15, [(0, 10), (1, 9), (2, 10)]), (15, [(0, 10), (1, 10), (2, 9)]), (15, [(0, 11), (1, 9), (2, 9)])],
  [(-13, [(0, 0), (1, 1), (2, 1)])],
  [(-13, [(0, 0), (1, 1), (2, 1)]), (-13, [(0, 0), (1, 1), (2, 2)]), (-13, [(0, 0), (1, 2), (2, 1)]), (-13, [(0, 0), (1, 1), (2, 1)]), (15, [(0, 9), (1, 12), (2, 12)])],
  [(-13, [(0, 0), (1, 1), (2, 1)]), (-13, [(0, 0), (1, 1), (2, 2)]), (-13, [(0, 0), (1, 1), (2, 3)]), (-13, [(0, 0), (1, 2), (2, 1)]), (-13, [(0, 0), (1, 2), (2, 2)]), (-13, [(0, 0), (1, 3), (2, 1)]), (-13, [(0, 0), (1, 1), (2, 1)]), (-13, [(0, 0), (1, 1), (2, 2)]), (-13, [(0, 0), (1, 2), (2, 1)]), (-13, [(0, 0), (1, 1), (2, 1)]), (15, [(0, 9), (1, 12), (2, 12)]), (15, [(0, 9), (1, 12), (2, 13)]), (15, [(0, 9), (1, 13), (2, 12)]), (15, [(0, 10), (1, 12), (2, 12)])],
  [(-13, [(0, 1), (1, 0), (2, 4)])],
  [(-13, [(0, 1), (1, 0), (2, 4)]), (-13, [(0, 1), (1, 0), (2, 5)]), (-13, [(0, 1), (1, 0), (2, 4)]), (-13, [(0, 2), (1, 0), (2, 4)]), (15, [(0, 12), (1, 9), (2, 14)])],
  [(-13, [(0, 1), (1, 0), (2, 4)]), (-13, [(0, 1), (1, 0), (2, 5)]), (-13, [(0, 1), (1, 0), (2, 6)]), (-13, [(0, 1), (1, 0), (2, 4)]), (-13, [(0, 1), (1, 0), (2, 5)]), (-13, [(0, 1), (1, 0), (2, 4)]), (-13, [(0, 2), (1, 0), (2, 4)]), (-13, [(0, 2), (1, 0), (2, 5)]), (-13, [(0, 2), (1, 0), (2, 4)]), (-13, [(0, 3), (1, 0), (2, 4)]), (15, [(0, 12), (1, 9), (2, 14)]), (15, [(0, 12), (1, 9), (2, 15)]), (15, [(0, 12), (1, 10), (2, 14)]), (15, [(0, 13), (1, 9), (2, 14)])],
  [(-13, [(0, 1), (1, 1), (2, 7)])],
  [(-13, [(0, 1), (1, 1), (2, 7)]), (-13, [(0, 1), (1, 1), (2, 8)]), (-13, [(0, 1), (1, 2), (2, 7)]), (-13, [(0, 2), (1, 1), (2, 7)]), (15, [(0, 12), (1, 12), (2, 16)])],
  [(-13, [(0, 4), (1, 4), (2, 0)])],
  [(-13, [(0, 4), (1, 4), (2, 0)]), (-13, [(0, 4), (1, 4), (2, 0)]), (-13, [(0, 4), (1, 5), (2, 0)]), (-13, [(0, 5), (1, 4), (2, 0)]), (15, [(0, 14), (1, 14), (2, 9)])],
  [(-13, [(0, 4), (1, 4), (2, 0)]), (-13, [(0, 4), (1, 4), (2, 0)]), (-13, [(0, 4), (1, 4), (2, 0)]), (-13, [(0, 4), (1, 5), (2, 0)]), (-13, [(0, 4), (1, 5), (2, 0)]), (-13, [(0, 4), (1, 6), (2, 0)]), (-13, [(0, 5), (1, 4), (2, 0)]), (-13, [(0, 5), (1, 4), (2, 0)]), (-13, [(0, 5), (1, 5), (2, 0)]), (-13, [(0, 6), (1, 4), (2, 0)]), (15, [(0, 14), (1, 14), (2, 9)]), (15, [(0, 14), (1, 14), (2, 10)]), (15, [(0, 14), (1, 15), (2, 9)]), (15, [(0, 15), (1, 14), (2, 9)])],
  [(-13, [(0, 4), (1, 7), (2, 1)])],
  [(-13, [(0, 4), (1, 7), (2, 1)]), (-13, [(0, 4), (1, 7), (2, 2)]), (-13, [(0, 4), (1, 8), (2, 1)]), (-13, [(0, 5), (1, 7), (2, 1)]), (15, [(0, 14), (1, 16), (2, 12)])],
  [(-13, [(0, 7), (1, 4), (2, 4)])],
  [(-13, [(0, 7), (1, 4), (2, 4)]), (-13, [(0, 7), (1, 4), (2, 5)]), (-13, [(0, 7), (1, 5), (2, 4)]), (-13, [(0, 8), (1, 4), (2, 4)]), (15, [(0, 16), (1, 14), (2, 14)])],
  [(-13, [(0, 7), (1, 7), (2, 7)])]
]
def certR0 : Array Score := #[some (0), some (0), some (0), some (0), some (0), some (0), some (0), some (0), some (0), some (0), some (0), some (0), some (0), some (0), some (0), some (0), some (0)]
def certR1 : Array Score := #[some (12), some (-16), some (12), some (12), some (12), some (12), some (12), some (-16), some (12), some (12), some (12), some (12), some (-16), some (12), some (12), some (12), some (-16)]
def certR2 : Array Score := #[some (12), some (12), some (12), some (12), some (-16), some (12), some (12), some (-16), some (12), some (12), some (12), some (12), some (12), some (12), some (-16), some (12), some (-16)]
def certR3 : Array Score := #[some (12), some (12), some (12), some (12), some (12), some (12), some (12), some (12), some (12), some (-16), some (12), some (12), some (-16), some (12), some (-16), some (12), some (-16)]
def certR4 : Array Score := #[some (15), some (-13), some (15), some (15), some (-13), some (15), some (15), some (-13), some (15), some (-13), some (15), some (15), some (-13), some (15), some (-13), some (15), some (-13)]
def certR5 : Array Score := #[some (18), some (-38), some (-10), some (18), some (18), some (18), some (18), some (-38), some (-10), some (18), some (18), some (18), some (-38), some (-10), some (18), some (18), some (-38)]
def certR6 : Array Score := #[some (18), some (-10), some (18), some (18), some (-10), some (18), some (18), some (-38), some (-10), some (18), some (18), some (18), some (-10), some (18), some (-10), some (18), some (-38)]
def certR7 : Array Score := #[some (18), some (-10), some (18), some (18), some (18), some (18), some (18), some (-10), some (18), some (-10), some (18), some (18), some (-38), some (-10), some (-10), some (18), some (-38)]
def certR8 : Array Score := #[some (18), some (18), some (18), some (18), some (-38), some (-10), some (18), some (-38), some (-10), some (18), some (18), some (18), some (18), some (18), some (-38), some (-10), some (-38)]
def certR9 : Array Score := #[some (18), some (18), some (18), some (18), some (-10), some (18), some (18), some (-10), some (18), some (-10), some (18), some (18), some (-10), some (18), some (-38), some (-10), some (-38)]
def certR10 : Array Score := #[some (18), some (18), some (18), some (18), some (18), some (18), some (18), some (18), some (18), some (-38), some (-10), some (18), some (-38), some (-10), some (-38), some (-10), some (-38)]
def certR11 : Array Score := #[some (19), some (-37), some (-9), some (19), some (-9), some (19), some (19), none, some (-37), some (19), some (19), some (19), some (-37), some (-9), some (-9), some (19), none]
def certR12 : Array Score := #[some (19), some (-37), some (-9), some (19), some (19), some (19), some (19), some (-37), some (-9), some (-9), some (19), some (19), none, some (-37), some (-9), some (19), none]
def certR13 : Array Score := #[some (19), some (-9), some (19), some (19), some (-37), some (-9), some (19), none, some (-37), some (19), some (19), some (19), some (-9), some (19), some (-37), some (-9), none]
def certR14 : Array Score := #[some (19), some (-9), some (19), some (19), some (19), some (19), some (19), some (-9), some (19), some (-37), some (-9), some (19), none, some (-37), some (-37), some (-9), none]
def certR15 : Array Score := #[some (19), some (19), some (19), some (19), some (-37), some (-9), some (19), some (-37), some (-9), some (-9), some (19), some (19), some (-9), some (19), none, some (-37), none]
def certR16 : Array Score := #[some (19), some (19), some (19), some (19), some (-9), some (19), some (19), some (-9), some (19), some (-37), some (-9), some (19), some (-37), some (-9), none, some (-37), none]
def certR17 : Array Score := #[some (20), some (-8), some (-8), some (20), some (-8), some (-8), some (20), some (-8), some (-8), some (20), some (20), some (20), some (-8), some (-8), some (-8), some (-8), some (-8)]
def certR18 : Array Score := #[some (20), some (-8), some (-8), some (20), some (20), some (20), some (20), some (-8), some (-8), some (-8), some (-8), some (20), some (-8), some (-8), some (-8), some (-8), some (-8)]
def certR19 : Array Score := #[some (20), some (20), some (20), some (20), some (-8), some (-8), some (20), some (-8), some (-8), some (-8), some (-8), some (20), some (-8), some (-8), some (-8), some (-8), some (-8)]
def certR20 : Array Score := #[some (21), some (-7), some (21), some (21), some (-7), some (21), some (21), some (-35), some (-7), some (-7), some (21), some (21), some (-35), some (-7), some (-7), some (21), some (-35)]
def certR21 : Array Score := #[some (21), some (-7), some (21), some (21), some (-7), some (21), some (21), some (-35), some (-7), some (-7), some (21), some (21), some (-7), some (21), some (-35), some (-7), some (-35)]
def certR22 : Array Score := #[some (21), some (-7), some (21), some (21), some (-7), some (21), some (21), some (-7), some (21), some (-7), some (21), some (21), some (-35), some (-7), some (-35), some (-7), some (-35)]
def certR23 : Array Score := #[some (22), some (-6), some (-6), some (22), some (-6), some (22), some (22), some (-34), some (-6), some (-6), some (22), some (22), some (-34), some (-6), some (-6), some (22), some (-34)]
def certR24 : Array Score := #[some (22), some (-6), some (22), some (22), some (-6), some (-6), some (22), some (-34), some (-6), some (-6), some (22), some (22), some (-6), some (22), some (-34), some (-6), some (-34)]
def certR25 : Array Score := #[some (22), some (-6), some (22), some (22), some (-6), some (22), some (22), some (-6), some (22), some (-6), some (-6), some (22), some (-34), some (-6), some (-34), some (-6), some (-34)]
def certR26 : Array Score := #[some (23), some (-33), some (-5), some (23), some (-5), some (-5), some (23), some (-33), some (-5), some (23), some (23), some (23), some (-33), some (-5), some (-5), some (-5), some (-33)]
def certR27 : Array Score := #[some (23), some (-33), some (-5), some (23), some (23), some (23), some (23), some (-33), some (-5), some (-5), some (-5), some (23), some (-33), some (-5), some (-5), some (-5), some (-33)]
def certR28 : Array Score := #[some (23), some (-5), some (-5), some (23), some (-33), some (-5), some (23), some (-33), some (-5), some (23), some (23), some (23), some (-5), some (-5), some (-33), some (-5), some (-33)]
def certR29 : Array Score := #[some (23), some (-5), some (-5), some (23), some (23), some (23), some (23), some (-5), some (-5), some (-33), some (-5), some (23), some (-33), some (-5), some (-33), some (-5), some (-33)]
def certR30 : Array Score := #[some (23), some (23), some (23), some (23), some (-33), some (-5), some (23), some (-33), some (-5), some (-5), some (-5), some (23), some (-5), some (-5), some (-33), some (-5), some (-33)]
def certR31 : Array Score := #[some (23), some (23), some (23), some (23), some (-5), some (-5), some (23), some (-5), some (-5), some (-33), some (-5), some (23), some (-33), some (-5), some (-33), some (-5), some (-33)]
def certR32 : Array Score := #[some (24), some (-32), some (-4), some (24), some (-32), some (-4), some (24), some (-32), some (-4), some (24), some (24), some (24), some (-32), some (-4), some (-32), some (-4), some (-32)]
def certR33 : Array Score := #[some (24), some (-32), some (-4), some (24), some (-4), some (24), some (24), some (-32), some (-4), some (-4), some (24), some (24), some (-32), some (-4), some (-32), some (-4), some (-32)]
def certR34 : Array Score := #[some (24), some (-32), some (-4), some (24), some (24), some (24), some (24), some (-32), some (-4), some (-32), some (-4), some (24), some (-32), some (-4), some (-32), some (-4), some (-32)]
def certR35 : Array Score := #[some (24), some (-4), some (24), some (24), some (-32), some (-4), some (24), some (-32), some (-4), some (-4), some (24), some (24), some (-32), some (-4), some (-32), some (-4), some (-32)]
def certR36 : Array Score := #[some (24), some (-4), some (24), some (24), some (-4), some (24), some (24), some (-32), some (-4), some (-32), some (-4), some (24), some (-32), some (-4), some (-32), some (-4), some (-32)]
def certR37 : Array Score := #[some (24), some (24), some (24), some (24), some (-32), some (-4), some (24), some (-32), some (-4), some (-32), some (-4), some (24), some (-32), some (-4), some (-32), some (-4), some (-32)]
def certR38 : Array Score := #[some (25), none, some (-31), some (-3), some (-3), some (25), some (25), none, some (-31), some (25), some (25), some (25), none, some (-31), some (-3), some (25), none]
def certR39 : Array Score := #[some (25), none, some (-31), some (-3), some (25), some (25), some (25), none, some (-31), some (-3), some (25), some (25), none, some (-31), some (-3), some (25), none]
def certR40 : Array Score := #[some (25), some (-31), some (-3), some (25), some (-3), some (-3), some (25), none, some (-31), some (25), some (25), some (25), some (-31), some (-3), some (-3), some (-3), none]
def certR41 : Array Score := #[some (25), some (-31), some (-3), some (25), some (-3), some (25), some (25), none, some (-31), some (-3), some (25), some (25), none, some (-31), some (-3), some (25), none]
def certR42 : Array Score := #[some (25), some (-31), some (-3), some (25), some (25), some (25), some (25), some (-31), some (-3), some (-3), some (-3), some (25), none, some (-31), some (-3), some (-3), none]
def certR43 : Array Score := #[some (25), some (-3), some (-3), some (-3), some (-3), some (-3), some (-3), some (-3), some (-3), some (25), some (25), some (25), some (-3), some (-3), some (-3), some (-3), some (-3)]
def certR44 : Array Score := #[some (25), some (-3), some (-3), some (-3), some (25), some (25), some (25), some (-3), some (-3), some (-3), some (-3), some (-3), some (-3), some (-3), some (-3), some (-3), some (-3)]
def certR45 : Array Score := #[some (25), some (-3), some (-3), some (25), some (-31), some (-3), some (25), none, some (-31), some (25), some (25), some (25), some (-3), some (-3), some (-31), some (-3), none]
def certR46 : Array Score := #[some (25), some (-3), some (-3), some (25), some (25), some (25), some (25), some (-3), some (-3), some (-31), some (-3), some (25), none, some (-31), some (-31), some (-3), none]
def certR47 : Array Score := #[some (25), some (-3), some (25), some (25), none, some (-31), some (-3), none, some (-31), some (25), some (25), some (25), some (-3), some (25), none, some (-31), none]
def certR48 : Array Score := #[some (25), some (-3), some (25), some (25), some (-31), some (-3), some (25), none, some (-31), some (-3), some (25), some (25), some (-3), some (25), none, some (-31), none]
def certR49 : Array Score := #[some (25), some (-3), some (25), some (25), some (-3), some (25), some (25), some (-3), some (25), some (-31), some (-3), some (25), none, some (-31), none, some (-31), none]
def certR50 : Array Score := #[some (25), some (-3), some (25), some (25), some (25), some (25), some (25), some (-3), some (25), none, some (-31), some (-3), none, some (-31), none, some (-31), none]
def certR51 : Array Score := #[some (25), some (25), some (25), some (25), none, some (-31), some (-3), none, some (-31), some (-3), some (25), some (25), some (-3), some (25), none, some (-31), none]
def certR52 : Array Score := #[some (25), some (25), some (25), some (25), some (-31), some (-3), some (25), some (-31), some (-3), some (-3), some (-3), some (25), some (-3), some (-3), none, some (-31), none]
def certR53 : Array Score := #[some (25), some (25), some (25), some (25), some (-3), some (-3), some (-3), some (-3), some (-3), some (-3), some (-3), some (-3), some (-3), some (-3), some (-3), some (-3), some (-3)]
def certR54 : Array Score := #[some (25), some (25), some (25), some (25), some (-3), some (-3), some (25), some (-3), some (-3), some (-31), some (-3), some (25), some (-31), some (-3), none, some (-31), none]
def certR55 : Array Score := #[some (25), some (25), some (25), some (25), some (-3), some (25), some (25), some (-3), some (25), none, some (-31), some (-3), none, some (-31), none, some (-31), none]
def certR56 : Array Score := #[some (26), some (-30), some (-2), some (26), some (-2), some (26), some (26), none, some (-30), some (-2), some (26), some (26), some (-30), some (-2), some (-30), some (-2), none]
def certR57 : Array Score := #[some (26), some (-30), some (-2), some (26), some (-2), some (26), some (26), some (-30), some (-2), some (-2), some (26), some (26), none, some (-30), some (-30), some (-2), none]
def certR58 : Array Score := #[some (26), some (-2), some (26), some (26), some (-30), some (-2), some (26), none, some (-30), some (-2), some (26), some (26), some (-30), some (-2), some (-30), some (-2), none]
def certR59 : Array Score := #[some (26), some (-2), some (26), some (26), some (-30), some (-2), some (26), some (-30), some (-2), some (-2), some (26), some (26), some (-30), some (-2), none, some (-30), none]
def certR60 : Array Score := #[some (26), some (-2), some (26), some (26), some (-2), some (26), some (26), some (-30), some (-2), some (-30), some (-2), some (26), none, some (-30), some (-30), some (-2), none]
def certR61 : Array Score := #[some (26), some (-2), some (26), some (26), some (-2), some (26), some (26), some (-30), some (-2), some (-30), some (-2), some (26), some (-30), some (-2), none, some (-30), none]
def certR62 : Array Score := #[some (27), some (-1), some (-1), some (27), some (-1), some (-1), some (27), some (-1), some (-1), some (-1), some (-1), some (27), some (-1), some (-1), some (-1), some (-1), some (-1)]
def certR63 : Array Score := #[some (29), none, none, some (-27), some (29), some (29), some (29), none, none, some (29), some (29), some (29), none, none, some (29), some (29), none]
def certR64 : Array Score := #[some (29), some (-27), some (1), some (29), some (-27), some (1), some (29), none, none, some (29), some (29), some (29), some (-27), some (1), some (-27), some (1), none]
def certR65 : Array Score := #[some (29), some (-27), some (1), some (29), some (1), some (1), some (29), some (-27), some (1), some (1), some (29), some (29), some (-27), some (1), some (-27), some (1), some (-27)]
def certR66 : Array Score := #[some (29), some (-27), some (1), some (29), some (1), some (29), some (29), some (-27), some (1), some (1), some (1), some (29), some (-27), some (1), some (-27), some (1), some (-27)]
def certR67 : Array Score := #[some (29), some (-27), some (1), some (29), some (29), some (29), some (29), some (-27), some (1), some (-27), some (1), some (29), none, none, some (-27), some (1), none]
def certR68 : Array Score := #[some (29), some (1), some (1), some (29), some (-27), some (1), some (29), some (-27), some (1), some (1), some (29), some (29), some (-27), some (1), some (-27), some (1), some (-27)]
def certR69 : Array Score := #[some (29), some (1), some (1), some (29), some (1), some (1), some (29), some (-27), some (-27), some (1), some (29), some (29), some (-27), some (1), some (-27), some (1), none]
def certR70 : Array Score := #[some (29), some (1), some (1), some (29), some (1), some (29), some (29), some (-27), some (1), some (-27), some (1), some (29), some (-27), some (1), some (-27), some (1), some (-27)]
def certR71 : Array Score := #[some (29), some (1), some (1), some (29), some (1), some (29), some (29), some (-27), some (1), some (1), some (1), some (29), some (-27), some (-27), some (-27), some (1), none]
def certR72 : Array Score := #[some (29), some (1), some (29), some (29), some (-27), some (1), some (29), some (-27), some (1), some (1), some (1), some (29), some (-27), some (1), some (-27), some (1), some (-27)]
def certR73 : Array Score := #[some (29), some (1), some (29), some (29), some (1), some (1), some (29), some (-27), some (1), some (-27), some (1), some (29), some (-27), some (1), some (-27), some (1), some (-27)]
def certR74 : Array Score := #[some (29), some (1), some (29), some (29), some (1), some (1), some (29), some (-27), some (1), some (1), some (1), some (29), some (-27), some (1), some (-27), some (-27), none]
def certR75 : Array Score := #[some (29), some (29), some (29), some (29), none, none, some (-27), none, none, some (29), some (29), some (29), some (29), some (29), none, none, none]
def certR76 : Array Score := #[some (29), some (29), some (29), some (29), some (-27), some (1), some (29), some (-27), some (1), some (-27), some (1), some (29), some (-27), some (1), none, none, none]
def certR77 : Array Score := #[some (29), some (29), some (29), some (29), some (29), some (29), some (29), some (29), some (29), none, none, some (-27), none, none, none, none, none]
def certR78 : Array Score := #[some (30), none, some (-26), some (2), some (2), some (30), some (30), none, none, some (30), some (30), some (30), none, some (-26), some (2), some (30), none]
def certR79 : Array Score := #[some (30), none, some (-26), some (2), some (30), some (30), some (30), none, some (-26), some (2), some (30), some (30), none, none, some (2), some (30), none]
def certR80 : Array Score := #[some (30), some (-26), some (2), some (30), some (-26), some (2), some (30), some (-26), some (2), some (-26), some (2), some (30), some (-26), some (2), some (-26), some (2), some (-26)]
def certR81 : Array Score := #[some (30), some (-26), some (2), some (30), some (2), some (30), some (30), none, some (-26), some (2), some (30), some (30), none, some (-26), some (-26), some (2), none]
def certR82 : Array Score := #[some (30), some (2), some (30), some (30), none, some (-26), some (2), none, none, some (30), some (30), some (30), some (2), some (30), none, some (-26), none]
def certR83 : Array Score := #[some (30), some (2), some (30), some (30), some (-26), some (2), some (30), none, some (-26), some (2), some (30), some (30), some (-26), some (2), none, some (-26), none]
def certR84 : Array Score := #[some (30), some (2), some (30), some (30), some (2), some (30), some (30), some (-26), some (2), some (-26), some (2), some (30), none, some (-26), none, some (-26), none]
def certR85 : Array Score := #[some (30), some (2), some (30), some (30), some (30), some (30), some (30), some (2), some (30), none, some (-26), some (2), none, none, none, some (-26), none]
def certR86 : Array Score := #[some (30), some (30), some (30), some (30), none, some (-26), some (2), none, some (-26), some (2), some (30), some (30), some (2), some (30), none, none, none]
def certR87 : Array Score := #[some (30), some (30), some (30), some (30), some (2), some (30), some (30), some (2), some (30), none, some (-26), some (2), none, some (-26), none, none, none]
def certR88 : Array Score := #[some (31), none, some (-25), some (3), some (3), some (31), some (31), none, some (-25), some (3), some (31), some (31), none, some (-25), some (-25), some (3), none]
def certR89 : Array Score := #[some (31), some (-25), some (3), some (3), some (-25), some (3), some (31), none, some (-25), some (31), some (31), some (31), some (-25), some (3), some (-25), some (3), none]
def certR90 : Array Score := #[some (31), some (-25), some (3), some (3), some (31), some (31), some (31), some (-25), some (3), some (-25), some (3), some (31), none, some (-25), some (-25), some (3), none]
def certR91 : Array Score := #[some (31), some (-25), some (3), some (31), some (-25), some (3), some (3), none, some (-25), some (31), some (31), some (31), some (-25), some (3), some (-25), some (3), none]
def certR92 : Array Score := #[some (31), some (-25), some (3), some (31), some (-25), some (3), some (31), none, some (-25), some (3), some (31), some (31), none, some (-25), some (-25), some (3), none]
def certR93 : Array Score := #[some (31), some (-25), some (3), some (31), some (-25), some (3), some (31), none, some (-25), some (3), some (31), some (31), some (-25), some (3), none, some (-25), none]
def certR94 : Array Score := #[some (31), some (-25), some (3), some (31), some (3), some (31), some (31), none, some (-25), some (-25), some (3), some (31), none, some (-25), some (-25), some (3), none]
def certR95 : Array Score := #[some (31), some (-25), some (3), some (31), some (3), some (31), some (31), some (-25), some (3), some (-25), some (3), some (31), none, some (-25), none, some (-25), none]
def certR96 : Array Score := #[some (31), some (-25), some (3), some (31), some (31), some (31), some (31), some (-25), some (3), some (-25), some (3), some (3), none, some (-25), some (-25), some (3), none]
def certR97 : Array Score := #[some (31), some (3), some (31), some (31), none, some (-25), some (3), none, some (-25), some (3), some (31), some (31), some (-25), some (3), none, some (-25), none]
def certR98 : Array Score := #[some (31), some (3), some (31), some (31), some (-25), some (3), some (31), none, some (-25), some (-25), some (3), some (31), some (-25), some (3), none, some (-25), none]
def certR99 : Array Score := #[some (31), some (3), some (31), some (31), some (-25), some (3), some (31), some (-25), some (3), some (-25), some (3), some (31), none, some (-25), none, some (-25), none]
def certR100 : Array Score := #[some (31), some (3), some (31), some (31), some (3), some (31), some (31), some (-25), some (3), none, some (-25), some (3), none, some (-25), none, some (-25), none]
def certR101 : Array Score := #[some (31), some (31), some (31), some (31), some (-25), some (3), some (3), some (-25), some (3), some (-25), some (3), some (31), some (-25), some (3), none, some (-25), none]
def certR102 : Array Score := #[some (31), some (31), some (31), some (31), some (-25), some (3), some (31), some (-25), some (3), some (-25), some (3), some (3), some (-25), some (3), none, some (-25), none]
def certR103 : Array Score := #[some (32), none, some (-24), some (4), some (-24), some (4), some (32), none, some (-24), some (4), some (32), some (32), none, some (-24), none, some (-24), none]
def certR104 : Array Score := #[some (32), none, some (-24), some (4), some (4), some (4), some (32), none, none, some (32), some (32), some (32), none, some (-24), some (4), some (4), none]
def certR105 : Array Score := #[some (32), none, some (-24), some (4), some (4), some (32), some (32), none, some (-24), some (-24), some (4), some (32), none, some (-24), none, some (-24), none]
def certR106 : Array Score := #[some (32), none, some (-24), some (4), some (32), some (32), some (32), none, some (-24), some (4), some (4), some (32), none, none, some (4), some (4), none]
def certR107 : Array Score := #[some (32), some (-24), some (4), some (32), none, some (-24), some (4), none, some (-24), some (4), some (32), some (32), none, some (-24), none, some (-24), none]
def certR108 : Array Score := #[some (32), some (-24), some (4), some (32), some (-24), some (4), some (32), none, some (-24), some (-24), some (4), some (32), none, some (-24), none, some (-24), none]
def certR109 : Array Score := #[some (32), some (-24), some (4), some (32), some (4), some (32), some (32), none, some (-24), none, some (-24), some (4), none, some (-24), none, some (-24), none]
def certR110 : Array Score := #[some (32), some (4), some (4), some (32), none, some (-24), some (4), none, none, some (32), some (32), some (32), some (4), some (4), none, some (-24), none]
def certR111 : Array Score := #[some (32), some (4), some (4), some (32), some (32), some (32), some (32), some (4), some (4), none, some (-24), some (4), none, none, none, some (-24), none]
def certR112 : Array Score := #[some (32), some (4), some (32), some (32), none, some (-24), some (4), none, some (-24), some (-24), some (4), some (32), none, some (-24), none, some (-24), none]
def certR113 : Array Score := #[some (32), some (4), some (32), some (32), some (-24), some (4), some (32), none, some (-24), none, some (-24), some (4), none, some (-24), none, some (-24), none]
def certR114 : Array Score := #[some (32), some (32), some (32), some (32), none, some (-24), some (4), none, some (-24), some (4), some (4), some (32), some (4), some (4), none, none, none]
def certR115 : Array Score := #[some (32), some (32), some (32), some (32), some (4), some (4), some (32), some (4), some (4), none, some (-24), some (4), none, some (-24), none, none, none]
def certR116 : Array Score := #[some (33), none, some (-23), some (5), some (5), some (33), some (33), none, none, some (5), some (33), some (33), none, some (-23), some (-23), some (5), none]
def certR117 : Array Score := #[some (33), none, some (-23), some (5), some (5), some (33), some (33), none, some (-23), some (5), some (33), some (33), none, none, some (-23), some (5), none]
def certR118 : Array Score := #[some (33), some (-23), some (5), some (5), some (-23), some (5), some (33), none, none, some (33), some (33), some (33), some (-23), some (5), some (-23), some (5), none]
def certR119 : Array Score := #[some (33), some (-23), some (5), some (5), some (5), some (5), some (33), some (-23), some (5), some (5), some (5), some (33), some (-23), some (5), some (5), some (5), some (-23)]
def certR120 : Array Score := #[some (33), some (-23), some (5), some (5), some (33), some (33), some (33), some (-23), some (5), some (-23), some (5), some (33), none, none, some (-23), some (5), none]
def certR121 : Array Score := #[some (33), some (-23), some (5), some (33), some (-23), some (5), some (5), none, none, some (33), some (33), some (33), some (-23), some (5), some (-23), some (5), none]
def certR122 : Array Score := #[some (33), some (-23), some (5), some (33), some (-23), some (5), some (33), none, none, some (5), some (33), some (33), none, some (-23), some (-23), some (5), none]
def certR123 : Array Score := #[some (33), some (-23), some (5), some (33), some (-23), some (5), some (33), none, none, some (5), some (33), some (33), some (-23), some (5), none, some (-23), none]
def certR124 : Array Score := #[some (33), some (-23), some (5), some (33), some (5), some (33), some (33), none, some (-23), some (-23), some (5), some (33), none, none, some (-23), some (5), none]
def certR125 : Array Score := #[some (33), some (-23), some (5), some (33), some (5), some (33), some (33), some (-23), some (5), some (-23), some (5), some (33), none, none, none, some (-23), none]
def certR126 : Array Score := #[some (33), some (-23), some (5), some (33), some (33), some (33), some (33), some (-23), some (5), some (-23), some (5), some (5), none, none, some (-23), some (5), none]
def certR127 : Array Score := #[some (33), some (5), some (5), some (33), some (-23), some (5), some (5), some (-23), some (5), some (5), some (5), some (33), some (5), some (5), some (-23), some (5), some (-23)]
def certR128 : Array Score := #[some (33), some (5), some (5), some (33), some (5), some (5), some (33), some (5), some (5), some (-23), some (5), some (5), some (-23), some (5), some (-23), some (5), some (-23)]
def certR129 : Array Score := #[some (33), some (5), some (33), some (33), none, some (-23), some (5), none, none, some (5), some (33), some (33), some (-23), some (5), none, some (-23), none]
def certR130 : Array Score := #[some (33), some (5), some (33), some (33), none, some (-23), some (5), none, some (-23), some (5), some (33), some (33), some (-23), some (5), none, none, none]
def certR131 : Array Score := #[some (33), some (5), some (33), some (33), some (-23), some (5), some (33), none, some (-23), some (-23), some (5), some (33), some (-23), some (5), none, none, none]
def certR132 : Array Score := #[some (33), some (5), some (33), some (33), some (-23), some (5), some (33), some (-23), some (5), some (-23), some (5), some (33), none, some (-23), none, none, none]
def certR133 : Array Score := #[some (33), some (5), some (33), some (33), some (5), some (33), some (33), some (-23), some (5), none, some (-23), some (5), none, none, none, some (-23), none]
def certR134 : Array Score := #[some (33), some (5), some (33), some (33), some (5), some (33), some (33), some (-23), some (5), none, some (-23), some (5), none, some (-23), none, none, none]
def certR135 : Array Score := #[some (33), some (33), some (33), some (33), some (-23), some (5), some (5), some (-23), some (5), some (-23), some (5), some (33), some (-23), some (5), none, none, none]
def certR136 : Array Score := #[some (33), some (33), some (33), some (33), some (-23), some (5), some (33), some (-23), some (5), some (-23), some (5), some (5), some (-23), some (5), none, none, none]
def certR137 : Array Score := #[some (34), none, none, some (-22), some (6), some (34), some (34), none, none, some (6), some (34), some (34), none, none, some (-22), some (6), none]
def certR138 : Array Score := #[some (34), none, some (-22), some (6), some (-22), some (6), some (34), none, none, some (6), some (34), some (34), none, none, some (-22), some (6), none]
def certR139 : Array Score := #[some (34), none, some (-22), some (6), some (-22), some (6), some (34), none, none, some (6), some (34), some (34), none, some (-22), none, some (-22), none]
def certR140 : Array Score := #[some (34), none, some (-22), some (6), some (6), some (6), some (34), none, some (-22), some (6), some (6), some (34), none, some (-22), some (6), some (6), none]
def certR141 : Array Score := #[some (34), none, some (-22), some (6), some (6), some (34), some (34), none, none, some (-22), some (6), some (34), none, none, some (-22), some (6), none]
def certR142 : Array Score := #[some (34), none, some (-22), some (6), some (6), some (34), some (34), none, some (-22), some (-22), some (6), some (34), none, none, none, some (-22), none]
def certR143 : Array Score := #[some (34), some (-22), some (6), some (6), some (6), some (6), some (6), some (-22), some (6), some (6), some (6), some (6), some (-22), some (6), some (6), some (6), some (-22)]
def certR144 : Array Score := #[some (34), some (-22), some (6), some (34), none, some (-22), some (6), none, none, some (6), some (34), some (34), none, some (-22), none, some (-22), none]
def certR145 : Array Score := #[some (34), some (-22), some (6), some (34), none, some (-22), some (6), none, none, some (6), some (34), some (34), some (-22), some (6), none, none, none]
def certR146 : Array Score := #[some (34), some (-22), some (6), some (34), some (6), some (34), some (34), none, some (-22), none, some (-22), some (6), none, none, none, some (-22), none]
def certR147 : Array Score := #[some (34), some (-22), some (6), some (34), some (6), some (34), some (34), some (-22), some (6), none, some (-22), some (6), none, none, none, none, none]
def certR148 : Array Score := #[some (34), some (6), some (6), some (6), some (-22), some (6), some (6), some (-22), some (6), some (6), some (6), some (6), some (6), some (6), some (-22), some (6), some (-22)]
def certR149 : Array Score := #[some (34), some (6), some (6), some (6), some (6), some (6), some (6), some (6), some (6), some (-22), some (6), some (6), some (-22), some (6), some (-22), some (6), some (-22)]
def certR150 : Array Score := #[some (34), some (6), some (6), some (34), none, some (-22), some (6), none, some (-22), some (6), some (6), some (34), some (6), some (6), none, some (-22), none]
def certR151 : Array Score := #[some (34), some (6), some (6), some (34), some (6), some (6), some (34), some (6), some (6), none, some (-22), some (6), none, some (-22), none, some (-22), none]
def certR152 : Array Score := #[some (34), some (6), some (34), some (34), none, none, some (-22), none, none, some (6), some (34), some (34), some (-22), some (6), none, none, none]
def certR153 : Array Score := #[some (34), some (6), some (34), some (34), none, some (-22), some (6), none, none, some (-22), some (6), some (34), some (-22), some (6), none, none, none]
def certR154 : Array Score := #[some (34), some (6), some (34), some (34), none, some (-22), some (6), none, some (-22), some (-22), some (6), some (34), none, some (-22), none, none, none]
def certR155 : Array Score := #[some (34), some (6), some (34), some (34), some (-22), some (6), some (34), none, some (-22), none, some (-22), some (6), none, some (-22), none, none, none]
def certR156 : Array Score := #[some (34), some (6), some (34), some (34), some (-22), some (6), some (34), some (-22), some (6), none, some (-22), some (6), none, none, none, none, none]
def certR157 : Array Score := #[some (34), some (6), some (34), some (34), some (6), some (34), some (34), some (-22), some (6), none, none, some (-22), none, none, none, none, none]
def certR158 : Array Score := #[some (35), none, none, none, some (35), some (35), some (35), none, none, some (35), some (35), some (35), none, none, some (35), some (35), none]
def certR159 : Array Score := #[some (35), some (-21), some (7), some (7), some (-21), some (7), some (7), some (-21), some (7), some (7), some (35), some (35), some (-21), some (7), some (-21), some (7), some (-21)]
def certR160 : Array Score := #[some (35), some (-21), some (7), some (7), some (7), some (35), some (35), some (-21), some (7), some (-21), some (7), some (7), some (-21), some (7), some (-21), some (7), some (-21)]
def certR161 : Array Score := #[some (35), some (7), some (35), some (35), some (-21), some (7), some (7), some (-21), some (7), some (-21), some (7), some (7), some (-21), some (7), some (-21), some (7), some (-21)]
def certR162 : Array Score := #[some (35), some (35), some (35), some (35), none, none, none, none, none, some (35), some (35), some (35), some (35), some (35), none, none, none]
def certR163 : Array Score := #[some (35), some (35), some (35), some (35), some (35), some (35), some (35), some (35), some (35), none, none, none, none, none, none, none, none]
def certR164 : Array Score := #[some (36), none, none, some (-20), some (-20), some (8), some (36), none, none, some (36), some (36), some (36), none, none, some (-20), some (8), none]
def certR165 : Array Score := #[some (36), none, none, some (-20), some (8), some (8), some (36), none, none, some (8), some (36), some (36), none, none, some (-20), some (8), none]
def certR166 : Array Score := #[some (36), none, none, some (-20), some (8), some (36), some (36), none, none, some (8), some (8), some (36), none, none, some (-20), some (8), none]
def certR167 : Array Score := #[some (36), none, none, some (-20), some (36), some (36), some (36), none, none, some (-20), some (8), some (36), none, none, some (-20), some (8), none]
def certR168 : Array Score := #[some (36), some (-20), some (8), some (8), some (-20), some (8), some (8), some (-20), some (8), some (8), some (8), some (36), some (-20), some (8), some (-20), some (8), some (-20)]
def certR169 : Array Score := #[some (36), some (-20), some (8), some (8), some (-20), some (8), some (36), none, some (-20), some (8), some (8), some (36), some (-20), some (8), some (-20), some (8), none]
def certR170 : Array Score := #[some (36), some (-20), some (8), some (8), some (8), some (8), some (36), some (-20), some (8), some (-20), some (8), some (8), some (-20), some (8), some (-20), some (8), some (-20)]
def certR171 : Array Score := #[some (36), some (-20), some (8), some (8), some (8), some (8), some (36), some (-20), some (8), some (-20), some (8), some (36), none, some (-20), some (-20), some (8), none]
def certR172 : Array Score := #[some (36), some (-20), some (8), some (36), none, none, some (-20), none, none, some (36), some (36), some (36), some (-20), some (8), none, none, none]
def certR173 : Array Score := #[some (36), some (-20), some (8), some (36), some (-20), some (8), some (8), none, some (-20), some (8), some (8), some (36), some (-20), some (8), some (-20), some (8), none]
def certR174 : Array Score := #[some (36), some (-20), some (8), some (36), some (-20), some (8), some (36), none, none, some (-20), some (8), some (36), none, none, some (-20), some (8), none]
def certR175 : Array Score := #[some (36), some (-20), some (8), some (36), some (-20), some (8), some (36), none, none, some (-20), some (8), some (36), some (-20), some (8), none, none, none]
def certR176 : Array Score := #[some (36), some (-20), some (8), some (36), some (-20), some (8), some (36), some (-20), some (8), some (-20), some (8), some (36), none, none, none, none, none]
def certR177 : Array Score := #[some (36), some (-20), some (8), some (36), some (8), some (8), some (36), some (-20), some (8), some (-20), some (8), some (8), none, some (-20), some (-20), some (8), none]
def certR178 : Array Score := #[some (36), some (-20), some (8), some (36), some (36), some (36), some (36), some (-20), some (8), none, none, some (-20), none, none, none, none, none]
def certR179 : Array Score := #[some (36), some (8), some (8), some (36), none, none, some (-20), none, none, some (8), some (36), some (36), some (-20), some (8), none, none, none]
def certR180 : Array Score := #[some (36), some (8), some (8), some (36), some (-20), some (8), some (8), some (-20), some (8), some (-20), some (8), some (8), some (-20), some (8), some (-20), some (8), some (-20)]
def certR181 : Array Score := #[some (36), some (8), some (8), some (36), some (-20), some (8), some (8), some (-20), some (8), some (-20), some (8), some (36), some (-20), some (8), none, some (-20), none]
def certR182 : Array Score := #[some (36), some (8), some (8), some (36), some (-20), some (8), some (36), some (-20), some (8), some (-20), some (8), some (8), some (-20), some (8), none, some (-20), none]
def certR183 : Array Score := #[some (36), some (8), some (8), some (36), some (8), some (36), some (36), some (-20), some (8), none, none, some (-20), none, none, none, none, none]
def certR184 : Array Score := #[some (36), some (8), some (36), some (36), none, none, some (-20), none, none, some (8), some (8), some (36), some (-20), some (8), none, none, none]
def certR185 : Array Score := #[some (36), some (8), some (36), some (36), some (8), some (8), some (36), some (-20), some (8), none, none, some (-20), none, none, none, none, none]
def certR186 : Array Score := #[some (36), some (36), some (36), some (36), none, none, some (-20), none, none, some (-20), some (8), some (36), some (-20), some (8), none, none, none]
def certR187 : Array Score := #[some (36), some (36), some (36), some (36), some (-20), some (8), some (36), some (-20), some (8), none, none, some (-20), none, none, none, none, none]
def certR188 : Array Score := #[some (37), some (-19), some (-19), some (9), some (-19), some (9), some (37), none, some (-19), some (9), some (9), some (37), some (-19), some (-19), some (-19), some (9), none]
def certR189 : Array Score := #[some (37), some (-19), some (-19), some (9), some (9), some (9), some (37), some (-19), some (-19), some (-19), some (9), some (37), none, some (-19), some (-19), some (9), none]
def certR190 : Array Score := #[some (37), some (-19), some (9), some (9), some (-19), some (9), some (9), some (-19), some (9), some (9), some (9), some (9), some (-19), some (9), some (-19), some (9), some (-19)]
def certR191 : Array Score := #[some (37), some (-19), some (9), some (9), some (-19), some (9), some (37), none, some (-19), some (-19), some (9), some (37), none, some (-19), some (-19), some (9), none]
def certR192 : Array Score := #[some (37), some (-19), some (9), some (9), some (9), some (9), some (9), some (-19), some (9), some (-19), some (9), some (9), some (-19), some (9), some (-19), some (9), some (-19)]
def certR193 : Array Score := #[some (37), some (-19), some (9), some (37), some (-19), some (-19), some (9), none, some (-19), some (9), some (9), some (37), some (-19), some (9), some (-19), some (-19), none]
def certR194 : Array Score := #[some (37), some (-19), some (9), some (37), some (-19), some (9), some (9), none, some (-19), some (-19), some (9), some (37), some (-19), some (9), none, some (-19), none]
def certR195 : Array Score := #[some (37), some (-19), some (9), some (37), some (-19), some (9), some (37), some (-19), some (9), some (-19), some (9), some (9), none, some (-19), none, some (-19), none]
def certR196 : Array Score := #[some (37), some (-19), some (9), some (37), some (9), some (9), some (37), some (-19), some (9), some (-19), some (-19), some (9), none, some (-19), some (-19), some (-19), none]
def certR197 : Array Score := #[some (37), some (9), some (9), some (9), some (-19), some (9), some (9), some (-19), some (9), some (-19), some (9), some (9), some (-19), some (9), some (-19), some (9), some (-19)]
def certR198 : Array Score := #[some (37), some (9), some (9), some (37), some (-19), some (-19), some (9), some (-19), some (-19), some (-19), some (9), some (37), some (-19), some (9), none, some (-19), none]
def certR199 : Array Score := #[some (37), some (9), some (9), some (37), some (-19), some (9), some (37), some (-19), some (9), some (-19), some (-19), some (9), some (-19), some (-19), none, some (-19), none]
def certR200 : Array Score := #[some (38), none, none, none, some (10), some (38), some (38), none, none, some (10), some (38), some (38), none, none, some (-18), some (10), none]
def certR201 : Array Score := #[some (38), none, none, some (-18), some (-18), some (10), some (38), none, none, some (10), some (38), some (38), none, none, some (-18), some (10), none]
def certR202 : Array Score := #[some (38), none, none, some (-18), some (10), some (38), some (38), none, none, some (-18), some (10), some (38), none, none, some (-18), some (10), none]
def certR203 : Array Score := #[some (38), none, some (-18), some (10), none, some (-18), some (10), none, none, some (38), some (38), some (38), none, some (-18), none, some (-18), none]
def certR204 : Array Score := #[some (38), none, some (-18), some (10), some (-18), some (10), some (10), none, none, some (10), some (38), some (38), none, some (-18), none, some (-18), none]
def certR205 : Array Score := #[some (38), none, some (-18), some (10), some (-18), some (10), some (38), none, none, some (10), some (38), some (38), none, none, none, some (-18), none]
def certR206 : Array Score := #[some (38), none, some (-18), some (10), some (10), some (10), some (10), none, some (-18), some (10), some (10), some (10), none, some (-18), some (10), some (10), none]
def certR207 : Array Score := #[some (38), none, some (-18), some (10), some (10), some (38), some (38), none, none, some (-18), some (10), some (38), none, none, none, some (-18), none]
def certR208 : Array Score := #[some (38), none, some (-18), some (10), some (10), some (38), some (38), none, some (-18), some (-18), some (10), some (10), none, none, none, some (-18), none]
def certR209 : Array Score := #[some (38), none, some (-18), some (10), some (38), some (38), some (38), none, some (-18), none, some (-18), some (10), none, none, none, some (-18), none]
def certR210 : Array Score := #[some (38), some (-18), some (10), some (10), none, some (-18), some (10), none, none, some (10), some (38), some (38), none, some (-18), none, some (-18), none]
def certR211 : Array Score := #[some (38), some (-18), some (10), some (10), some (-18), some (10), some (38), none, some (-18), some (10), some (10), some (38), some (-18), some (10), none, some (-18), none]
def certR212 : Array Score := #[some (38), some (-18), some (10), some (10), some (10), some (10), some (38), some (-18), some (10), some (-18), some (10), some (38), none, some (-18), none, some (-18), none]
def certR213 : Array Score := #[some (38), some (-18), some (10), some (10), some (10), some (38), some (38), none, some (-18), none, some (-18), some (10), none, none, none, some (-18), none]
def certR214 : Array Score := #[some (38), some (-18), some (10), some (38), none, none, some (-18), none, none, some (10), some (38), some (38), some (-18), some (10), none, none, none]
def certR215 : Array Score := #[some (38), some (-18), some (10), some (38), none, some (-18), some (10), none, none, some (10), some (38), some (38), none, some (-18), none, none, none]
def certR216 : Array Score := #[some (38), some (-18), some (10), some (38), some (-18), some (10), some (10), none, some (-18), some (10), some (10), some (38), none, some (-18), some (-18), some (10), none]
def certR217 : Array Score := #[some (38), some (-18), some (10), some (38), some (-18), some (10), some (38), none, none, some (-18), some (10), some (38), none, none, none, none, none]
def certR218 : Array Score := #[some (38), some (-18), some (10), some (38), some (10), some (10), some (38), none, some (-18), some (-18), some (10), some (10), none, some (-18), some (-18), some (10), none]
def certR219 : Array Score := #[some (38), some (-18), some (10), some (38), some (10), some (38), some (38), none, some (-18), none, some (-18), some (10), none, none, none, none, none]
def certR220 : Array Score := #[some (38), some (-18), some (10), some (38), some (10), some (38), some (38), some (-18), some (10), none, none, some (-18), none, none, none, none, none]
def certR221 : Array Score := #[some (38), some (10), some (10), some (10), none, some (-18), some (10), none, some (-18), some (10), some (10), some (10), some (10), some (10), none, some (-18), none]
def certR222 : Array Score := #[some (38), some (10), some (10), some (10), some (10), some (10), some (10), some (10), some (10), none, some (-18), some (10), none, some (-18), none, some (-18), none]
def certR223 : Array Score := #[some (38), some (10), some (10), some (38), some (-18), some (10), some (10), some (-18), some (10), some (-18), some (10), some (38), none, some (-18), none, some (-18), none]
def certR224 : Array Score := #[some (38), some (10), some (10), some (38), some (-18), some (10), some (38), none, some (-18), some (-18), some (10), some (10), some (-18), some (10), none, some (-18), none]
def certR225 : Array Score := #[some (38), some (10), some (38), some (38), none, none, none, none, none, some (10), some (38), some (38), some (-18), some (10), none, none, none]
def certR226 : Array Score := #[some (38), some (10), some (38), some (38), none, none, some (-18), none, none, some (-18), some (10), some (38), some (-18), some (10), none, none, none]
def certR227 : Array Score := #[some (38), some (10), some (38), some (38), none, some (-18), some (10), none, none, some (-18), some (10), some (38), none, some (-18), none, none, none]
def certR228 : Array Score := #[some (38), some (10), some (38), some (38), none, some (-18), some (10), none, some (-18), some (-18), some (10), some (10), none, some (-18), none, none, none]
def certR229 : Array Score := #[some (38), some (10), some (38), some (38), some (-18), some (10), some (10), none, some (-18), none, some (-18), some (10), none, some (-18), none, none, none]
def certR230 : Array Score := #[some (38), some (10), some (38), some (38), some (-18), some (10), some (38), none, some (-18), none, some (-18), some (10), none, none, none, none, none]
def certR231 : Array Score := #[some (38), some (10), some (38), some (38), some (-18), some (10), some (38), some (-18), some (10), none, none, some (-18), none, none, none, none, none]
def certR232 : Array Score := #[some (38), some (10), some (38), some (38), some (10), some (38), some (38), some (-18), some (10), none, none, none, none, none, none, none, none]
def certR233 : Array Score := #[some (38), some (38), some (38), some (38), none, some (-18), some (10), none, some (-18), none, some (-18), some (10), none, some (-18), none, none, none]
def certArray : Array (Array Score) := #[certR0, certR1, certR2, certR3, certR4, certR5, certR6, certR7, certR8, certR9, certR10, certR11, certR12, certR13, certR14, certR15, certR16, certR17, certR18, certR19, certR20, certR21, certR22, certR23, certR24, certR25, certR26, certR27, certR28, certR29, certR30, certR31, certR32, certR33, certR34, certR35, certR36, certR37, certR38, certR39, certR40, certR41, certR42, certR43, certR44, certR45, certR46, certR47, certR48, certR49, certR50, certR51, certR52, certR53, certR54, certR55, certR56, certR57, certR58, certR59, certR60, certR61, certR62, certR63, certR64, certR65, certR66, certR67, certR68, certR69, certR70, certR71, certR72, certR73, certR74, certR75, certR76, certR77, certR78, certR79, certR80, certR81, certR82, certR83, certR84, certR85, certR86, certR87, certR88, certR89, certR90, certR91, certR92, certR93, certR94, certR95, certR96, certR97, certR98, certR99, certR100, certR101, certR102, certR103, certR104, certR105, certR106, certR107, certR108, certR109, certR110, certR111, certR112, certR113, certR114, certR115, certR116, certR117, certR118, certR119, certR120, certR121, certR122, certR123, certR124, certR125, certR126, certR127, certR128, certR129, certR130, certR131, certR132, certR133, certR134, certR135, certR136, certR137, certR138, certR139, certR140, certR141, certR142, certR143, certR144, certR145, certR146, certR147, certR148, certR149, certR150, certR151, certR152, certR153, certR154, certR155, certR156, certR157, certR158, certR159, certR160, certR161, certR162, certR163, certR164, certR165, certR166, certR167, certR168, certR169, certR170, certR171, certR172, certR173, certR174, certR175, certR176, certR177, certR178, certR179, certR180, certR181, certR182, certR183, certR184, certR185, certR186, certR187, certR188, certR189, certR190, certR191, certR192, certR193, certR194, certR195, certR196, certR197, certR198, certR199, certR200, certR201, certR202, certR203, certR204, certR205, certR206, certR207, certR208, certR209, certR210, certR211, certR212, certR213, certR214, certR215, certR216, certR217, certR218, certR219, certR220, certR221, certR222, certR223, certR224, certR225, certR226, certR227, certR228, certR229, certR230, certR231, certR232, certR233]

def cert (i : Fin 234) : Row := fun s => certArray[i.val]![s.val]!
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
def Covered (r : Row) : Prop := good r ∨ (let b := cached (floorEmpty r); (List.finRange 234).any (fun i => decide (rowLe (cert i) b)) = true)
instance (r : Row) : Decidable (Covered r) := by unfold Covered; infer_instance
def weights : Array Int := #[-39,-11,-11,-11,-11,-11,-11,17,17,-11,-11,-11,17,17,17,17,45]
def rootScore (r : Row) : Score := (List.finRange 17).foldl (fun x i => smax x (sadd (some (weights[i.val]!)) (r i))) none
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
theorem sound {a b : Row} (h : rowLe a b) (h0 : nonnegative b) (hn : ¬good b) (hc : Covered a) : ∃ i : Fin 234, rowLe (cert i) b := by
  cases hc with
  | inl g => exact False.elim (hn (sle_trans g (h 0)))
  | inr e =>
    obtain ⟨i,_,hi⟩ := List.any_eq_true.mp e
    have hm : rowLe (cert i) (cached (floorEmpty a)) := of_decide_eq_true hi
    rw [cached_eq] at hm
    exact ⟨i,fun s => sle_trans (hm s) (floor_le h h0 s)⟩
theorem fold_mono {a b : Row} (h : rowLe a b) (l : List (Fin 17)) (x y : Score) (hxy : sle x y) :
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
theorem roots_checked : ∀ i : Fin 234, rootOK (cert i) := by native_decide
def easyTerm : Term := (-13, [(0,0),(1,0),(2,0)])
def easy (a b c : Row) : Prop := sle (some 39) (evalTerm (inputs a b c) easyTerm)
instance (a b c : Row) : Decidable (easy a b c) := by unfold easy; infer_instance
theorem left_le (a b : Score) : sle a (smax a b) := by cases a <;> cases b <;> simp [sle,smax] <;> omega
theorem easy_sound {a b c : Row} (h : easy a b c) : Covered (introduce a b c) := by
  apply Or.inl
  unfold good introduce evalRow
  change sle (some 39) (smax (evalTerm (inputs a b c) easyTerm) _)
  exact sle_trans h (left_le _ _)

def indices := List.finRange 234
theorem mem_prefix (i : Fin 234) (n : Nat) (h : i.val < n) :
    i ∈ indices.take n := by
  apply List.mem_take_iff_getElem.mpr
  have hm : i.val < min n indices.length := by simp [indices]; omega
  exact ⟨i.val, hm, by simp [indices]⟩
theorem mem_indices (i : Fin 234) : i ∈ indices := by
  exact List.mem_of_mem_take (mem_prefix i 234 i.isLt)
def p0 (i : Fin 234) : Nat := ((cert i 0).getD 0).toNat
theorem p0_ok : ∀ i : Fin 234, cert i 0 = some (Int.ofNat (p0 i)) := by native_decide
def cutTable : Array Nat := #[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 4, 4, 5, 5, 5, 11, 17, 20, 23, 26, 32, 38, 56, 62, 63, 63, 78, 88, 103, 116, 137, 158, 164, 188, 200, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234]
def cutoff (t : Nat) : Nat := cutTable[t]!
theorem cutoff_check : ∀ (t : Fin 53) (k : Fin 234), cutoff t.val ≤ k.val → t.val ≤ p0 k := by native_decide
theorem cutoff_valid (t : Nat) (ht : t < 53) (k : Fin 234) (hk : cutoff t ≤ k.val) : t ≤ p0 k :=
  cutoff_check ⟨t,ht⟩ k hk
def parThresh (i : Fin 234) : Nat := 39 - p0 i
def introThresh (i j : Fin 234) : Nat := 52 - (p0 i + p0 j)
theorem par_easy (i j : Fin 234) (h : 39 ≤ p0 i + p0 j) : Covered (parallel (cert i) (cert j)) := by
  apply Or.inl
  unfold good parallel evalRow
  change sle (some 39) (smax (evalTerm (inputs (cert i) (cert j) zero) (0,[(0,0),(1,0)])) none)
  simp [evalTerm,evalList,inputs,sadd,smax,sle,p0_ok]
  omega
theorem intro_easy (i j k : Fin 234) (h : 52 ≤ p0 i + p0 j + p0 k) : Covered (introduce (cert i) (cert j) (cert k)) := by
  apply easy_sound
  simp [easy,easyTerm,evalTerm,evalList,inputs,sadd,sle,p0_ok]
  omega
def parWit : Array ByteArray := #[
  "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9fa0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebfc0c1c2c3c4c5c6c7c8c9cacbcccdcecfd0d1d2d3d4d5d6d7d8d9dadbdcdddedfe0e1e2e3e4e5e6e7e8e9".toUTF8,
  "0105060721260b0c0d380e4e4f40435354595a48293839585c5e6769595a62636758695c5e6c898968896a8f8f7678907b7d9281628f638574757a677c69".toUTF8,
  "02060809230b0d382f0f1040515254564c5b42653a303b5c61625b5e6b5f70656b5d696162708a74797a5e94946e5f98918486987294879b7b6781826c83".toUTF8,
  "0307090a240c380e0f1032514353554c574160663c3d315e62645c605d6d6671675f6d636471758d5c7c7e95955d6f8283939d998895739d697d6c848586".toUTF8,
  "0421232450585c5e6162648a8d9092999b9fa0a16c6c6cbfc2c3ccd0d2d5e4e5".toUTF8,
  "05260b0c583f4e4f40514389898a8d8b8e67696c".toUTF8,
  "060b0d385c4e40515253548a89908e919acb6970".toUTF8,
  "070c380e5e4f5143535455898d8b929a9367d071".toUTF8,
  "080d2f0f614052534b564c908b989a98996b6c70".toUTF8,
  "09380f1062515354564c578b8e9193999b6b6de4".toUTF8,
  "0a0e1032644354554c574d8e929a9d9b9d6c6d71".toUTF8,
  "0b4e40518a898a89908b8ea489cbcfd7d9".toUTF8,
  "0c4f51438d89898d8b8e9289a7cdd1d9db".toUTF8,
  "0d405253908a908b98919acbcdacd998e3".toUTF8,
  "0e435455928d8e929a939dcfd1d9b2e69d".toUTF8,
  "0f53564c998b919a98999bd7d998e6bae9".toUTF8,
  "10544c579b8e9a93999b9dd9dbe39de9bb".toUTF8,
  "11595b419f67cb676b6b6c".toUTF8,
  "125a4260a06969d06c6d6d".toUTF8,
  "13486566a16c707170e471".toUTF8,
  "14293a3c6c".toUTF8,
  "1538303d6c".toUTF8,
  "16393b316c".toUTF8,
  "17585c5ebf".toUTF8,
  "185c6162c2".toUTF8,
  "195e6264c3".toUTF8,
  "1a675b5ccc".toUTF8,
  "1b695e60d0".toUTF8,
  "1c596b5dd2".toUTF8,
  "1d5a5f6dd5".toUTF8,
  "1e627066e4".toUTF8,
  "1f636571e5".toUTF8,
  "20676b67".toUTF8,
  "21585d5f".toUTF8,
  "2269696d".toUTF8,
  "235c6163".toUTF8,
  "245e6264".toUTF8,
  "256c7071".toUTF8,
  "26898a75".toUTF8,
  "2789748d".toUTF8,
  "2868795c".toUTF8,
  "29897a7c".toUTF8,
  "2a6a5e7e".toUTF8,
  "2b8f9495".toUTF8,
  "2c8f9495".toUTF8,
  "2d766e5d".toUTF8,
  "2e785f6f".toUTF8,
  "2f909882".toUTF8,
  "307b9183".toUTF8,
  "317d8493".toUTF8,
  "3292869d".toUTF8,
  "33819899".toUTF8,
  "34627288".toUTF8,
  "358f9495".toUTF8,
  "36638773".toUTF8,
  "37859b9d".toUTF8,
  "38747b69".toUTF8,
  "3975677d".toUTF8,
  "3a7a816c".toUTF8,
  "3b678284".toUTF8,
  "3c7c6c85".toUTF8,
  "3d698386".toUTF8,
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
  "e2".toUTF8,
  "e3".toUTF8,
  "e4".toUTF8,
  "e5".toUTF8,
  "e6".toUTF8,
  "e7".toUTF8,
  "e8".toUTF8,
  "e9".toUTF8
]

def introWit : Array ByteArray := #[
  "0421233e50585c77617f008a8c908f96949f8f94a9ada8bcc1beccced2ceddddeaeaeaeaeaeaeaeaeaeaeaea01eaeaeaeaea01eaea02ea02eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea00eaeaeaeaeaeaea01ea02eaeaeaeaeaeaeaea05eaeaea06ea08eaeaeaeaeaea0bea05ea0dea08eaeaeaeaeaeaeaeaeaea05ea11eaeaeaea0606ea08eaeaeaeaeaea0beaea0b0b0d11ea11eaeaea0d0d06eaea0b0dea00eaeaeaeaeaea1aeaeaeaeaeaea1a05ea1cea1c0bea0dea08eaea20ea1aeaea201a1cea1ceaeaeaeaeaea26ea2626eaeaea26eaeaeaea280b0b2f2bea2deaeaea2f2f0d0d062f21eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea05eaeaeaeaea05eaea06ea06eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea00eaeaeaeaeaeaea05ea06eaeaeaeaeaeaeaea26eaeaea0bea0deaeaeaeaeaea4eea26ea40ea0deaeaeaeaeaeaeaeaeaea26ea59eaeaeaea0b0bea0deaeaeaeaeaea26eaea4e264059ea59eaeaea40400beaea2640ea00eaeaeaeaeaea67eaeaeaeaeaea6726ea59ea5926ea28ea0deaea67ea67eaea676759ea59eaeaeaeaeaea89ea893feaeaea4eeaeaeaea684e26908fea76eaeaea907940400b5224eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea07eaeaeaeaea07eaea09ea09eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea00eaeaeaeaeaeaea07ea09eaeaeaeaeaeaeaea0ceaeaea38ea0feaeaeaeaeaea51ea0cea53ea0feaeaeaeaeaeaeaeaeaea0cea41eaeaeaea3838ea0feaeaeaeaeaea39eaea51393b41ea41eaeaea533b38eaea393bea00eaeaeaeaeaea5ceaeaeaeaeaea5c0cea5dea5d38ea3aea0feaea67ea5ceaea675c5dea5deaeaeaeaeaea75ea754feaeaea58eaeaeaea5c51398295ea5deaeaea8261533b38563eeaeaeaeaeaeaeaeaea00eaeaea01ea02ea0508eaeaeaeaea04ea05ea050808eaea05ea0608eaeaeaea05ea05ea05eaea0401ea08080802eaeaeaea060611eaeaea0b05eaea0b0b0d0d0dea0800eaea20eaeaea0600ea00eaea26eaeaea0b0b05ea0d0d062f08eaea2626ea400bea002f0d2f00eaeaea5926eaeaea0b0b055b00eaea0d0d06062f08eaeaea674e2659eaea0b0b5b006b00ea522f0d0d06eaea262fea00eaea893f9f595959ea5b4040201a05ea5b5b1c0b980d4b0867679f598f6b5b201a946b1ceaea89eaeaea674e2626ea595926eaea5b40280b0b6b005b2dea98522f2f0d0d062f50eaeaeaeaeaeaeaeaea04eaeaea0cea15ea0c18eaeaeaeaea21ea27ea273018eaea27ea3830eaeaeaea27ea0cea27eaea210cea30181815eaeaeaea383841eaeaea5827eaea58585d5c5cea3000eaea67eaeaea380cea15eaea27eaeaea745827ea7b5d386130eaea8989ea8b74ea27917b9118eaeaea6727eaeaea7458276b67eaea7b5d38386130eaeaeaa5898967eaea74586b9f9167ea91917b5d38eaea586bea00eaeac8c8cc8b6767eacc8b8b676727eacccc6758d65c983058eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea26eaeaeaeaea26eaea0bea0beaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea05eaeaeaeaeaeaea26ea0beaeaeaeaeaeaeaea3feaeaea4eea40eaeaeaeaeaea89ea26ea8aea28eaeaeaeaeaeaeaeaeaea3fea67eaeaeaea4e4eea405eeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0ceaeaeaeaea0ceaea38ea38eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea07eaeaeaeaeaeaea0cea38eaeaeaeaeaeaeaea4feaeaea51ea53eaeaeaeaeaea89ea27ea8bea3aeaeaeaeaeaeaeaeaeaea4fea67eaeaeaea5151ea5377eaeaeaeaeaeaeaeaea01eaeaea05ea06ea260deaeaeaeaea0bea26ea260d0deaea26ea0b0deaeaeaea26ea26ea26eaea0b05ea0d0d0d06eaeaeaea0b0b59eaeaea2626eaea2626402828ea0d00eaea67eaeaea0b05ea06eaea26eaeaea4e2626ea40400b2f0deaea893fea8a4eea269040520deaeaea6726eaeaea4e2626cb59eaea40400b0b2f0d64eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0eeaeaeaeaea0eeaea10ea10eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0aeaeaeaeaeaeaea0eea10eaeaeaeaeaeaeaea43eaeaea54ea4ceaeaeaeaeaea8eea2eea9aea36eaeaeaeaeaeaeaeaeaea43ea6ceaeaeaea5454ea4c80eaeaeaeaeaeaeaeaea03eaeaea07ea09ea0c0feaeaeaeaea16ea0cea0c0f0feaea0cea380feaeaeaea0cea0cea0ceaea1607ea0f0f0f09eaeaeaea383841eaeaea390ceaea38383b3a3aea0f00eaea67eaeaea3807ea09eaea27eaeaea51390cea533b38330feaea754fea6751ea0c8253560feaeaea6727eaeaea51390c6b41eaea533b3838330f00eaea0004eaea01ea0200ea05ea010802ea05080606040b0d04ea05ea000800ea0b050d0608ea26ea0b05ea00ea00ea0d00002f080000000b0b0d0d060600eaea1a0b051c280b0b0d0d0dea0800ea26200bea0d06002f0026ea26ea40400b0b052f0d0d062f0867ea26266b400bea002f0d2f004e26ea5926ea40400b0b055b00522f0d0d06062f088deaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea4feaeaeaeaea4feaea51ea51eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0ceaeaeaeaeaeaea4fea51eaeaeaeaeaeaeaea89eaeaea89ea8beaeaeaeaeaea89ea4feacdea5c8ceaeaeaeaeaeaeaeaea05eaeaea26ea0bea2628eaeaeaeaea26ea3fea264028eaea3fea4e40eaeaeaea3fea26ea26eaea2626ea4028280beaeaeaea4e4e67eaeaea893feaea4e4e8a6868ea4005eaeaa4eaeaea4e26ea0beaea3feaeaea89893fea8a8a4e7940eaeac89eeaa489ea26cb8a902892eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea43eaeaeaeaea43eaea54ea54eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0eeaeaeaeaeaeaea43ea54eaeaeaeaeaeaeaea8deaeaea8eea9aeaeaeaeaeaeacfea78ead9ea638feaea010beaea05ea0601ea26ea050d06ea260d0b0b0b26280bea26ea260d0dea2626400b0dea3fea4e26ea26ea26ea400b05520d2f0d064e2640400b0b59eaea67262659592626402828ea0d00ea3f674eea400b05520689ea26ea8a8a4e26269040400b2f0da4ea893fcb8a4eea269040520d97eaeaeaeaeaeaeaeaea0aeaeaea0eea10ea2e36eaeaeaeaea31ea43ea2e4c36eaea43ea544ceaeaeaea43ea2eea2eeaea310eea4c363610eaeaeaea54546ceaeaea7d43eaea5f5f846363ea4c0aeaeab0eaeaea540eea10eaea78eaeaea8e7d43ea9a8454874ceaea8e8dead98eea2e9a9a993695eaea0316eaea07ea0903ea0cea070f09ea0c0f383816383a16ea0cea0c0f0fea390c3b380fea4fea510cea27ea0cea531607560f330f095139533b383841eaea5c390c5d4538383b3a3aea0f00ea4f6751ea533807560975ea27ea676751390c82533b38330fcdea754fd76751ea0c8253560fa0eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea5aeaeaeaeaea5aeaea42ea42eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea00eaeaeaeaeaeaea5aea42eaeaeaeaeaeaeaea69eaeaea69ea6c8feaea050beaea26ea0b05ea26ea262d0bea261a260b26262826ea26ea262d28ea262659262dea3fea4e26ea26ea26ea4026266e2d5b280b4e267659262659eaea67262667682626595959ea2d00ea3f674eea7626266e0b89ea3fea8a8a4e2626cb7659265b2d95eaea0a19eaea0eea100aea2aea0e3410ea1b1e3c3c19474a19ea2aea2a3434ea5e2a623c34ea6aea5e2aea5aea2aea62190e72346534105e5e62623c3c50eaea6c5e2a6c6c4747624a4aea3400ea6a6c5eea623c0e72108dea5aea6c6c5e5e2a9962623c6534abeaeaeaeaeaeaeaeaea07eaeaea0cea38ea273aeaeaeaeaea39ea4fea27533aeaea4fea5153eaeaeaea4fea27ea27eaea390cea533a3a38eaeaeaea515167eaeaea754feaea5858675c5cea5307eaeacdeaeaea510cea38b1eaeaeaeaeaeaeaeaea07eaeaea0cea38ea0c3aeaeaeaeaea39ea4fea27533aeaea4fea5153eaeaeaea4fea0cea27eaea390cea533a3a38eaeaeaea51515ceaeaea754feaea5858675c5cea5307eaeacdeaeaea510cea38aaeaeaeaeaeaeaeaeaea04eaeaea0cea15ea2718eaeaeaeaea21ea27ea273018eaea27ea3830eaeaeaea27ea27ea27eaea210cea30181815eaeaeaea383867eaeaea5827eaea58585d5c5cea3000eaea67eaeaea380cea15bdeaeaeaeaeaeaeaeaea0ceaeaea27ea38ea2745eaeaeaeaea58ea4fea275d45eaea4fea585deaeaeaea4fea27ea27eaea5827ea5d454538eaeaeaea585867eaeaea754feaea5858676767ea5d0cc4eaeaeaeaeaeaeaeaea0eeaeaea2aea3cea2a4aeaeaeaeaea5eea6aea5a624aeaea6aea5e62eaeaeaea6aea2aea5aeaea5e2aea624a4a3ceaeaeaea5e5e6ceaeaea8d6aeaea69696c6c6cea620ec0eaea0421eaea0cea1504ea27ea0c3015ea2718383821585c21ea27ea273018ea58275d3830ea89ea7427ea27ea27ea7b210c913061181574587b5d383867eaea675827676758585d5c5cea3000d0eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea69eaeaeaeaea69eaea5eea5eeaeaeaeaeaeaeaceeaea0526eaea26ea0b05ea3fea26400bea26284e4e264e6826ea3fea264028ea893f8a4e40ea9eea893fea26ea26ea8a262690405b280b89898a8a4e4e67d5eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea5aeaeaeaeaea5aeaea5fea5feaeaeaeaeaeaeaceeaea0526eaea26ea0b00ea26ea262d0bea2628262626265926ea26ea262d28ea262659262dea3fea4e26ea26ea26ea7626266e2d5b280b4e267659262667deeaea0a31eaea0eea100aea43ea0e4c10ea2e365454315f6331ea43ea2e4c36ea7d4384544cea8dea8e43ea5aea2eea9a310e994c6536108e7d9a8454546cdeeaea0a19eaea0eea1000ea2aea0e3410ea2a343c3c19474a19ea2aea2a3434ea5e2a623c34ea6aea5e2aea5aea2aea62190e72346534105e5e62623c3c6ceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea69eaeaeaeaea69eaea69ea69eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0ceaeaea27ea38ea275ceaeaeaeaea58ea89ea277b5ceaea89ea747beaeaeaea89ea27ea27eaea5827ea7b5c5c38eaeaeaea747467eaeaea0526eaea26ea0b05ea3fea26400bea26284e4e264e6826ea3fea264028ea893f8a4e40ea9eea893fea26ea26ea8a262690405b280b89898a8a4e4e67eaeaeaeaeaeaeaeaeaea0eeaeaea43ea3dea5a62eaeaeaeaea5fea8dea5a8362eaea8dea6983eaeaeaea8dea5aea5aeaea5f43ea8362623deaeaeaea6969d4eaeaea0739eaea0cea3807ea4fea0c5338ea273a515139585c39ea4fea27533aea754f675153ea89ea894fea27ea27ea8b390c9153613a3889758b67515167eaeaea0a31eaea0eea100aea43ea0e4c10ea2e365454315f6331ea43ea2e4c36ea7d4384544cea8dea8e43ea5aea2eea9a310e994c6536108e7d9a8454546ceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea89eaeaeaeaea89eaea74ea74eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea26eaeaea3fea4eea3f68eaeaeaeaea89ea9eea3f8a68eaea9eea898aeaeaeaea9eea3fea3feaea893fea8a68684eeaeaeaea8989eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea6aeaeaeaeaea6aeaea5eea5eeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0ceaeaea4fea51ea4f5ceaeaeaeaea75ea89ea4f8b5ceaea89ea898beaeaeaea89ea4fea4feaea754fea8b5c5c51eaeaeaea8989eaeaea0526eaea26ea0b05ea3fea26400bea26284e4e264e6826ea3fea264028ea893f8a4e40ea9eea893fea26ea26ea8a262690405b280b89898a8a4e4eeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea8feaeaeaeaea8feaea94ea94eaeaeaeaeaea010506050b260b260d0b004e2640262d26592659260b26262826672659265959672626592659893f684e268f267626904026266e598f59264e2676592626eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea78eaeaeaeaea78eaea5fea5feaeaeaeaeaeaeaeaea0526eaea26ea0b00ea26ea262d0bea2628262626265926ea26ea262d28ea262659262dea3fea4e26ea26ea26ea7626266e2d5b280b4e2676592626eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea92eaeaeaeaea92eaea86ea86eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0eeaeaea43ea54ea4363eaeaeaeaea7dea8dea789a63eaea8dea8e9aeaeaeaea8dea43ea78eaea7d43ea9a636354eaeaeaea8e8eeaeaea0421eaea0cea1500ea27ea0c3015ea2718383821585c21ea27ea273018ea58275d3830ea89ea7427ea27ea27ea7b210c913061181574587b5d3838010506010b260b050d06004e2640050d0659260d0b0b0b26280b672659260d0d672626400b0d893f684e268f26762690400b05520d2f0d064e2640400b0beaeaeaeaeaeaeaeaeaea32eaeaea55ea57ea6f73eaeaeaeaea93ea92ea6f9b73eaea92ea939beaeaeaea92ea6fea6feaea9355ea9b737357eaeaeaea9393eaeaea0a31eaea0eea100aea43ea0e4c10ea2e365454315f6331ea43ea2e4c36ea7d4384544cea8dea8e43ea5aea2eea9a310e994c6536108e7d9a8454540307090a190c380e0f1000512a533234374160663c3c19474a645c605d606666675e60626466756a5c5e60958f5d608262643272669466375e5e62626464eaeaea0a19eaea0eea1000ea2aea0e3410ea2a343c3c19474a19ea2aea2a3434ea5e2a623c34ea6aea5e2aea5aea2aea62190e72346534105e5e62623c3c03070903160c38070f0900510c53070f09410c0f383816383a165c0c5d0c0f0f67390c3b380f754f5c510c95275d0c82531607560f330f095139533b3838eaeaeaeaeaeaeaeaeaea0ceaeaea4fea51ea4f5ceaeaeaeaea75ea89ea4f8b5ceaea89ea898beaeaeaea89ea4fea4feaea754fea8b5c5c51eaeaeaeaeaeaeaeaeaea0ceaeaea27ea38ea275ceaeaeaeaea58ea89ea277b5ceaea89ea747beaeaeaea89ea27ea27eaea5827ea7b5c5c38eaeaeaeaeaeaeaeaeaea0eeaeaea43ea54ea7863eaeaeaeaea7dea8dea789a63eaea8dea8e9aeaeaeaea8dea78ea78eaea7d43ea9a636354eaeaeaeaeaeaeaeaeaea0eeaeaea43ea3dea5a62eaeaeaeaea5fea8dea5a8362eaea8dea6983eaeaeaea8dea5aea5aeaea5f43ea8362623deaeaea0739eaea0cea3807ea4fea0c5338ea273a515139585c39ea4fea27533aea754f675153ea89ea894fea27ea27ea8b390c9153613a38eaeaea0739eaea0cea3807ea4fea0c5338ea273a515139585c39ea4fea27533aea754f675153ea89ea894fea27ea27ea8b390c9153613a38eaeaea1242eaea5aea4200ea69ea5a6c42ea5a50695e69696c69ea69ea696c6cea6969d3696ceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea1beaeaea69ea5eea696ceaeaeaeaea69eaeaea0c58eaea27ea380cea89ea277b38ea275c747458748a58eaeaea0526eaea26ea0b05ea3fea26400bea26284e4e264e6826eaeaeaeaeaeaeaeaeaea1deaeaea5aea5fea696ceaeaeaeaea69eaeaeaeaeaeaeaeaeaea2aeaeaea5aea47ea6a6ceaeaeaeaea69eaeaea0c58eaea27ea380cea4fea275d38ea2745585858586758eaeaea0c58eaea27ea380cea4fea275d38ea2745585858586758eaeaea0e5feaea43ea3d0eea8dea43833dea5a6269695f696c5feaeaea0e5eeaea2aea3c0eea6aea2a623cea5a4a5e5e5e696c5eeaeaea0e5eeaea2aea3c0eea6aea2a623cea5a4a5e5e5e696c5eeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0a31eaea0eea100aea43ea0e4c10ea2e365454315f633100000000000506000800000b050d0008000000000606000b0d00eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea26eaeaea3fea4eea3f68eaeaeaeaeaea2269eaea69ea6922eaa7ea69af69ea696ccfcf69eaeaeaeaeaeaeaeaeaea0ceaeaea4fea51ea4f5ceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0eeaeaea43ea54ea7863eaeaeaeaeaea0739eaea0cea3807ea4fea0c5338ea273a515139010506000b260b050d06004e2640050d0659260d0b0b0beaeaeaeaeaeaeaeaeaea32eaeaea55ea57ea6f73eaeaea03070900160c38070f0900510c53070f09410c0f383816eaeaeaeaeaeaeaeaeaea27eaeaea89ea74ea898aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea2626eaea26ea2626ea3fea267626ea3f59eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea43eaeaea8dea69ea8d6ceaeaeaeaeaeaeaeaeaea43eaeaea8dea69ea8d6ceaeaea0c75eaea4fea510cea89ea4f8b51ea4f5ceaeaea0c58eaea27ea380cea89ea277b38ea275c05260b05263f4e26400b05893f8a26400b672628eaeaeaeaeaeaeaeaeaea32eaeaea92ea86ead19beaeaea0e7deaea43ea540eea8dea439a54ea7863eaeaea0e5feaea43ea3d0eea8dea43833dea5a62070c3807394f510c533807894f8b0c533867273aeaeaea3264eaea32ea3732ea7eea328837ea60660a0e100a3143540e4c100a8e439a0e4c106c2e36eaeaeaeaeaeaeaeaeaea69eaeaeaa7eacfeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea2789eaea89ea7427eac8ea898b74eaeaea2689eaea3fea4e26ea9eea3f8a4eeaeaeaeaeaeaeaeaeaea6deaeaead1eadbeaeaea438eeaea8dea6943eaa7ea8dd9690c4f510c7589894f8b510c8989cd4f8b51eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea05260b00262626262d0b004e2676262d0beaeaea3293eaea92ea8632ead1ea929b860e43540e7d8d8e439a540ecf8dd9439a54eaeaea3293eaea55ea5732ea92ea559b570a0e1000192a3c0e3410005e2a620e3410eaeaeaeaeaeaeaeaeaea4feaeaeaeaeaeaeaeaeaea27eaeaeaeaeaeaeaeaeaeaeaeaeaea5a69eaea69ea695aeaeaea2626eaea26ea2626eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea43eaeaeaeaeaeaeaeaeaea43eaeaea0c75eaea4fea510ceaeaea0c58eaea27ea380c05260b05263f4e26400b05eaeaea606deaead0ea6d60125a42006969695a6c4200eaeaeaeaeaeaeaeaeaea55eaeaeaeaeaeaeaeaeaea32eaeaea0e7deaea43ea540eeaeaea0e5feaea43ea3d0e070c3807394f510c533807070c3807394f510c533807eaeaea3264eaea32ea37320a0e100a3143540e4c100aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea69a6eaeaea4f89eaeaea27890c27385a69eaeaeaeaeaeaeaeaeaea0c4f510c750c27380c580e433d606d125a4200a0eaeaea6d93125a420069eaeaeaeaeaeaeaea5593eaeaea32930e43540e7d0e433d0e5f070c380739eaeaeaeaeaeaeaeaeaea0c273827580e433d326deaeaeaeaea0000000000eaeaeaeaeaeaeaeaeaeaeaeaea89c8eaeaea3fc8eaeaeaa0d0eaeaea5a8e1b695e5a69eaeaea5a69eaeaeaeaeaeaeaea60d0eaeaea438eeaeaea438eeaeaea22691b695e1b6905260b0526eaeaeaeaea1d5a5f60d0eaeaea60d01d5a5f1d690c27380c58eaeaea9ddc0e2a3c0e5eeaeaea4d9d0a0e100a31eaeaea69eaeaea69226969a0eaeaea5a1b695e8feaeaea6deaeaea60226969221b695e1b1d5a5f95eaeaea6d1d5a5f1deaeaeaeaeaeaeaeaeaeaea89eaeaeaeaeaeaeaeaeaeaeaea27897469eaeaea4f27897427263f4e26eaeaeaeaeaeaea5aeaeaea5a274f5827eaeaeaeaeaeaeaeaeaeaea60eaeaea432a6a5e2a0c4f510c0c27380c3292866d2c8f9400eaeaea602e785f2eeaeaeaeaeaeaea9deaeaea5532928632327e64320e43540e0e433d0e070c380732555732".toUTF8,
  "23eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea06eaeaeaeaea06eaea08ea08eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea00eaeaeaeaeaeaea06ea08eaeaeaeaeaeaeaea0beaeaea0dea2feaeaeaeaeaea40ea0bea52ea2feaeaeaeaeaeaeaeaeaea0bea5beaeaeaea0d0dea2feaeaeaeaeaea40eaea40402f5bea5beaeaea522f0deaea402fea00eaeaeaeaeaea5beaeaeaeaeaea5b0bea6bea6b2dea2fea2feaea6bea5beaea6b5b6bea6beaeaeaeaeaea8aea8a4eeaeaea76eaeaeaea7940409894ea6eeaeaea9852522f0d4beaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0beaeaeaeaea0beaea0dea0deaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea38eaeaeaeaea38eaea0fea0feaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea00eaeaea06ea08ea0b2feaeaeaeaea0dea0bea0b2f2feaea0bea0d2feaeaeaea0bea0bea0beaea0d06ea2f2f2f08eaeaeaea0d0d5beaeaeaeaeaeaeaeaeaea15eaeaea38ea30ea3861eaeaeaeaea5dea74ea589161eaea74ea7b91eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea06eaeaea0bea0dea262feaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea09eaeaea38ea0fea3833eaeaeaeaeaea000deaea06ea0800ea0bea062f08ea0b2f0d0d0deaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0beaeaea4eea40ea4e79eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0640eaea0bea0d06ea4eea0b520dea262feaeaeaeaeaeaeaeaeaea10eaeaea54ea4cea5f87eaeaea093beaea38ea0f09ea51ea38560fea3833eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0b40eaea26ea2d0bea4eea266e2deaeaea1062eaea3cea3410ea5eea3c7234eaeaeaeaeaeaeaeaeaea38eaeaeaeaeaeaeaeaeaea38eaeaeaeaeaeaeaeaeaea15eaeaeaeaeaeaeaeaeaeaeaeaea155deaeaeaeaeaeaeaea0b8aeaeaeaeaeaeaeaea0b59eaeaea1084eaeaea1062eaeaeaeaeaeaeaeaeaeaeaeaea0b8aeaeaeaeaeaeaeaea3867eaeaea1084eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0beaeaeaea060b0d0beaeaeaeaeaeaea0beaeaeaeaeaeaeaeaeaeaea15060b0d06eaeaeaeaeaeaea1009380f10eaeaea1009380f09eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea38eaeaea38eaeaea42eaeaeaeaeaeaeaeaeaeaeaeaeaea00eaeaeaeaeaeaea06ea09eaeaeaeaeaeaeaea0beaeaea38ea10eaeaeaeaeaea51ea0bea54ea10eaeaeaeaeaeaeaeaeaea0bea42eaeaeaea3838ea10eaeaeaeaeaea38eaea51383d42ea42eaeaea543d38eaea383dea00eaeaeaeaeaea5eeaeaeaeaeaea5e0bea5fea5f38ea3cea10eaea69ea5eeaea695e5fea5feaeaeaeaeaea74ea744eeaeaea58eaeaeaea5e51388694ea5feaeaea8664543d3857".toUTF8,
  "24eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea07eaeaeaeaea07eaea09ea09eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea00eaeaeaeaeaeaea07ea09eaeaeaeaeaeaeaea0ceaeaea38ea0feaeaeaeaeaea51ea0cea53ea0feaeaeaeaeaeaeaeaeaea0cea41eaeaeaea3838ea0feaeaeaeaeaea39eaea51393b41ea41eaeaea533b38eaea393bea00eaeaeaeaeaea5ceaeaeaeaeaea5c0cea5dea5d38ea3aea0feaea67ea5ceaea675c5dea5deaeaeaeaeaea75ea754feaeaea58eaeaeaea5c51398295ea5deaeaea8261533b3856eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0ceaeaeaeaea0ceaea38ea38eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0eeaeaeaeaea0eeaea10ea10eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea00eaeaea07ea09ea0c0feaeaeaeaea16ea0cea0c0f0feaea0cea380feaeaeaea0cea0cea0ceaea1607ea0f0f0f09eaeaeaea383841eaeaeaeaeaeaeaeaeaea0eeaeaea43ea3dea4362eaeaeaeaea5fea8dea5a8362eaea8dea6983eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea07eaeaea0cea38ea273aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0aeaeaea0eea10ea2e36eaeaeaeaeaea0016eaea07ea0900ea0cea070f09ea0c0f383816eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0ceaeaea4fea51ea4f5ceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0739eaea0cea3807ea4fea0c5338ea273aeaeaeaeaeaeaeaeaeaea32eaeaea55ea57ea6f73eaeaea0a31eaea0eea100aea43ea0e4c10ea2e36eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0c39eaea27ea380cea4fea275d38eaeaea3264eaea32ea3732ea7eea328837eaeaeaeaeaeaeaeaeaea0eeaeaeaeaeaeaeaeaeaea0eeaeaeaeaeaeaeaeaeaea0eeaeaeaeaeaeaeaeaeaeaeaeaea0e5feaeaeaeaeaeaeaea0c75eaeaeaeaeaeaeaea0c58eaeaea3293eaeaea3264eaeaeaeaeaeaeaeaeaeaeaeaea0c75eaeaeaeaeaeaeaea0e7deaeaea3293eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0ceaeaeaea070c380ceaeaeaeaeaeaea0ceaeaeaeaeaeaeaeaeaeaea0e070c3807eaeaeaeaeaeaea320a0e1032eaeaea320a0e100aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0eeaeaea0eeaeaea60eaeaeaeaeaeaeaeaeaeaeaeaeaea00eaeaeaeaeaeaea07ea0aeaeaeaeaeaeaeaea0ceaeaea0eea32eaeaeaeaeaea43ea0cea55ea32eaeaeaeaeaeaeaeaeaea0cea60eaeaeaea0e0eea32eaeaeaeaeaea43eaea43433260ea60eaeaea55320eeaea4332ea00eaeaeaeaeaea60eaeaeaeaeaea600cea6dea6d2eea32ea32eaea6dea60eaea6d606dea6deaeaeaeaeaea8dea8d4feaeaea78eaeaeaea7e43439d95ea6feaeaea9d5555320e4d".toUTF8,
  "3eeaeaeaeaeaeaeaeaea00eaeaea01ea02ea0508eaeaeaeaea04ea05ea050808eaea05ea0608eaeaeaea05ea05ea05eaea0401ea08080802eaeaeaea060611eaeaea0b05eaea0b0b0d0d0dea0800eaea20eaeaea0600ea00eaea26eaeaea0b0b05ea0d0d062f08eaea2626ea400bea002f0d2f00eaeaea5926eaeaea0b0b055b00eaea0d0d06062f08eaeaea674e2659eaea0b0b5b006b00ea522f0d0d06eaea262fea00eaea893f9f595959ea5b4040201a05ea5b5b1c0b980d4b0867679f598f6b5b201a946b1ceaea89eaeaea674e2626ea595926eaea5b40280b0b6b005b2dea98522f2f0d0d062feaeaeaeaeaeaeaeaeaea00eaeaea05ea06ea260deaeaeaeaea0bea26ea260d0deaea26ea0b0deaeaeaea26ea26ea26eaea0b05ea0d0d0d06eaeaeaea0b0b59eaeaeaeaeaeaeaeaeaea00eaeaea07ea09ea0c0feaeaeaeaea16ea0cea0c0f0feaea0cea380feaeaeaea0cea0cea0ceaea1607ea0f0f0f09eaeaeaea383841eaeaea0004eaea00ea0000ea05ea000800ea00000606000b0d00ea05ea000800ea0b050d0608ea26ea0b05ea00ea00ea0d00002f080000000b0b0d0d060600eaeaea0421eaea0cea1500ea27ea0c3015ea2718383821585c21ea27ea273018ea58275d3830eaeaeaeaeaeaeaeaeaea05eaeaea26ea0bea2628eaeaeaeaeaeaeaeaeaeaeaeaea07eaeaea0cea38ea273aeaeaeaeaeaea000beaea05ea0600ea26ea050d06ea260d0b0b0beaeaeaeaeaeaeaeaeaea0aeaeaea0eea10ea2e36eaeaeaeaeaea0016eaea07ea0900ea0cea070f09ea0c0f38381600000000000506000800000b050d000800000000060600eaeaeaeaeaeaeaeaeaea0ceaeaea4fea51ea4f5ceaeaea0526eaea26ea0b05ea3fea26400bea2628eaeaeaeaeaeaeaeaeaea0eeaeaea43ea54ea7863010506000b260b050d06004e2640050d0659260deaeaea0a31eaea0eea100aea43ea0e4c10ea2e3603070900160c38070f0900510c53070f09410c0feaeaeaeaeaeaeaeaeaea00eaeaea5aea4205260b00262626262d0b004e2676262d0b0a0e1000192a3c0e3410005e2a620e3410eaeaea0739eaea0cea3807eaeaea0739eaea0cea3807eaeaea0021eaea0cea1500eaeaea0c58eaeaea0e5e040c150021eaeaeaeaea05260b0526eaeaeaeaea05260b00260a0e100a310a0e100019eaeaeaeaeaeaeaea0c5805260b0526eaeaea0e5f070c3807390a0e100a31eaeaeaeaeaeaea26eaeaeaeaeaeaea0c05260b05eaeaeaea05260b00eaeaeaea05260b00eaeaeaeaeaeaea0e040c150001050600eaeaea320a0e100a0a0e10000a0e100003070900eaeaea0ceaeaea0ceaeaea0eeaeaea0e070c3807070c3807125a4200eaeaea0c05eaea0c0c0e0e0eea0a00eaea22eaeaea0700ea00eaea26eaeaea0c0c05ea0e0e07320aeaea2726ea430cea00320e3200eaeaea5a26eaeaea0c0c056000eaea0e0e0707320aeaeaea694f275aeaea0c0c60006d00ea55320e0e07eaea2732ea00eaea893fa05a5a5aea604343221b05ea60601d0c9d0e4d0a6969a05a8f6d60221b956d1deaea89eaeaea694f2726ea5a5a27eaea60432a0c0c6d00602eea9d5532320e0e0732".toUTF8,
  "50eaeaeaeaeaeaeaeaea04eaeaea14ea0fea170feaeaeaeaea23ea29ea173333eaea29ea3a33eaeaeaea29ea17ea17eaea2314ea330f330feaeaeaea3a3a44eaeaea5c29eaea5c5c616161ea3300eaea6beaeaea3a14ea0feaea58eaeaea7a5c29ea81613a3333eaea8a89ea907aea1798819833eaeaea6758eaeaea7a5c296b6beaea81613a3a3333eaeaea8a8a8a67eaea7a5c6b9fb36bea989881613aeaea6761ea00eaeac989d2d2ccccea9090906b6b29ea6b6b6b5ce161e133eaeaeaeaeaeaeaeaeaea14eaeaea29ea3aea583aeaeaeaeaea5cea89ea588161eaea89ea7a81eaeaeaeaeaeaeaeaeaea10eaeaea3cea4cea5e4ceaeaeaeaea63ea7cea5e9965eaea7cea6c99eaeaea0423eaea14ea0f00ea29ea14330fea17333a3a235c6123ea29ea173333ea5c29613a33eaeaea246ceaea5eea6224ea8dea5e9962ea6970d9d96ceaeaeaeaeaeaeaeaeaea29eaeaeaeaeaeaeaeaeaea3ceaeaea145ceaea29ea3a14eaeaeaeaeaeaeaeaeaea37eaeaea1063eaea3cea4c1004140f0023293a14330f00eaeaeaeaeaeaeaea298aeaeaeaeaea14293a145ceaeaea379c103c4c1063eaeaeaeaea17585c1767103c4c3771eaeaea3cd9eaeaea3cd9eaeaea246ceaeaea5eeaeaea64245e6224eaeaeaea29897a29eaeaeaea17585c1737859b3737646637eaeaeaeaeaeaea5e29897a29eaeaea643c7c6c3c37859b37eaeaeaea29ea17ea17eaea2414ea37103710eaeaeaea3c3c46eaeaea5e29eaea5e5e646464ea3700eaea6deaeaea3c14ea10eaea58eaeaea7c5e29ea85643c3737eaea8d89ea927cea179d859d37eaeaea6958eaeaea7c5e296d6deaea85643c3c3737eaeaea8d8d8d69eaea7c5e6da0b76dea9d9d85643ceaea6964ea00eaeaca89d5d5d0d0ea9292926d6d29ea6d6d6d5ee864e837".toUTF8,
  "61eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0deaeaeaeaea0deaea2fea2feaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea08eaeaeaeaeaeaea0dea2feaeaeaeaeaeaeaea40eaeaea52ea4beaeaeaeaeaea90ea2dea98ea2feaeaeaeaeaeaeaeaeaea40ea6beaeaeaea5252ea4beaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea08eaeaea0dea2fea2d2feaeaeaeaeaeaeaeaeaeaeaeaea30eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea082feaeaeaeaeaeaeaeaeaeaeaeaeaeaea0deaeaeaeaeaeaea0feaeaeaeaeaeaea2deaeaea34eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0deaeaeaeaea0deaea0fea0feaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea08eaeaeaeaeaeaea0dea0feaeaeaeaeaeaeaea40eaeaea53ea4ceaeaeaeaeaea8bea2dea9aea34eaeaeaeaeaeaeaeaeaea40ea6ceaeaeaea5353ea4c".toUTF8,
  "62eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea38eaeaeaeaea38eaea0fea0feaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea09eaeaeaeaeaeaea38ea0feaeaeaeaeaeaeaea51eaeaea53ea56eaeaeaeaeaea8bea38ea91ea33eaeaeaeaeaeaeaeaeaea51ea6beaeaeaea5353ea56eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea09eaeaea38ea0fea3833eaeaeaeaeaeaeaeaeaeaeaeaea3deaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea093beaeaeaeaeaeaeaeaeaeaeaeaeaeaea38eaeaeaeaeaeaea10eaeaeaeaeaeaea38eaeaea37eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea38eaeaeaeaea38eaea10ea10eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea09eaeaeaeaeaeaea38ea10eaeaeaeaeaeaeaea51eaeaea54ea57eaeaeaeaeaea8eea38ea93ea37eaeaeaeaeaeaeaeaeaea51ea6deaeaeaea5454ea57".toUTF8,
  "7feaeaeaeaeaeaeaeaea02eaeaea06ea08ea0b2feaeaeaeaea0dea0bea0b2f2feaea0bea0d2feaeaeaea0bea0bea0beaea0d06ea2f2f2f08eaeaeaea0d0d5beaeaea400beaea2d2d2f2f2fea2f00eaea6beaeaea0d06ea08eaea26eaeaea40400bea522f0d2f2feaea8a4eea9040ea0b98524b2feaeaeacb26eaeaea40400b6b5beaea522f0d0d2f2feaeaeaeaeaeaeaeaeaea06eaeaea0bea0dea262feaeaeaeaeaeaeaeaeaeaeaeaea09eaeaea38ea0fea3833eaeaeaeaeaea000deaea06ea0800ea0bea062f08ea0b2f0d0d0deaeaea155deaea38ea3015eaeaeaeaeaeaeaeaeaeaeaeaea0640eaeaeaeaeaeaeaea093b020608000deaeaeaeaeaeaea0beaeaeaea060b0d06eaeaea1009380f09eaeaeaea0b262d0b103c3410eaeaea38eaeaea38eaeaea15eaea15ea0bea0b1010eaea0bea3810eaeaeaea0bea0bea0beaea1506ea10101009eaeaeaea383842eaeaea380beaea38383d3c3cea1000eaea69eaeaea3806ea09eaea26eaeaea51380bea543d383710eaea744eea6951ea0b86545710eaeaea6926eaeaea51380b6d42eaea543d38383710".toUTF8,
  "64eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0eeaeaeaeaea0eeaea10ea10eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0aeaeaeaeaeaeaea0eea10eaeaeaeaeaeaeaea43eaeaea54ea4ceaeaeaeaeaea8eea2eea9aea36eaeaeaeaeaeaeaeaeaea43ea6ceaeaeaea5454ea4ceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0aeaeaea0eea10ea2e36eaeaeaeaeaeaeaeaeaeaeaeaea32eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0a31eaeaeaeaeaeaeaeaeaeaeaeaeaeaea0eeaeaeaeaeaeaea32eaeaeaeaeaeaea2eeaeaea32eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0eeaeaeaeaea0eeaea32ea32eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0aeaeaeaeaeaeaea0eea32eaeaeaeaeaeaeaea43eaeaea55ea4deaeaeaeaeaea92ea2eea9dea32eaeaeaeaeaeaeaeaeaea43ea6deaeaeaea5555ea4d".toUTF8,
  "80eaeaeaeaeaeaeaeaea03eaeaea07ea09ea0c0feaeaeaeaea16ea0cea0c0f0feaea0cea380feaeaeaea0cea0cea0ceaea1607ea0f0f0f09eaeaeaea383841eaeaea390ceaea38383b3a3aea0f00eaea67eaeaea3807ea09eaea27eaeaea51390cea533b38330feaea754fea6751ea0c8253560feaeaea6727eaeaea51390c6b41eaea533b3838330feaeaeaeaeaeaeaeaeaea07eaeaea0cea38ea273aeaeaeaeaeaeaeaeaeaeaeaeaea0aeaeaea0eea10ea2e36eaeaeaeaeaea0016eaea07ea0900ea0cea070f09ea0c0f383816eaeaea0e5feaea43ea3d0eeaeaeaeaeaeaeaeaeaeaeaeaea0739eaeaeaeaeaeaeaea0a310307090016eaeaeaeaeaeaea0ceaeaeaea070c3807eaeaea320a0e100aeaeaeaea0c27380c32323732eaeaea0eeaeaea0eeaeaea0eeaea0eea0cea0c3232eaea0cea0e32eaeaeaea0cea0cea0ceaea0e07ea3232320aeaeaeaea0e0e60eaeaea430ceaea2e2e323232ea3200eaea6deaeaea0e07ea0aeaea27eaeaea43430cea55320e3232eaea8d4fea9243ea0c9d554d32eaeaead027eaeaea43430c6d60eaea55320e0e3232".toUTF8,
  "00eaea0004eaea01ea0200ea05ea010802ea05080606040b0d04ea05ea000800ea0b050d0608ea26ea0b05ea00ea00ea0d00002f080000000b0b0d0d060600eaea1a0b051c280b0b0d0d0dea0800ea26200bea0d06002f0026ea26ea40400b0b052f0d0d062f0867ea26266b400bea002f0d2f004e26ea5926ea40400b0b055b00522f0d0d06062f08eaeaea000beaea05ea0600ea26ea050d06ea260d0b0b0beaeaea0016eaea07ea0900ea0cea070f09ea0c0f38381600000000000506000800000b050d000800000000060600040c15002127380c301500eaeaea0526eaeaea0739010506000beaeaea0a3103070900160000000000eaeaea0c05260b05eaeaea0e010506000a0e100a03070900eaeaea0005260b000a0e1000070c3807070c3807040c15000c0e04ea05ea000a00ea0c050e070aea26ea0c05ea00ea00ea0e0000320a0000000c0c0e0e070700eaea1b0c051d2a0c0c0e0e0eea0a00ea26220cea0e0700320027ea26ea43430c0c05320e0e07320a69ea27266d430cea00320e32004f27ea5a26ea43430c0c05600055320e0e0707320a".toUTF8,
  "99eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea53eaeaeaeaea53eaea56ea56eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0feaeaeaeaeaeaea53ea56eaeaeaeaeaeaeaea8beaeaea91ea98eaeaeaeaeaead7ea5dea98ea56eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0feaeaea53ea56ea5d56eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0feaeaeaeaeaeaeaeaeaeaeaeaeaeaea53eaeaeaeaeaeaea4ceaeaeaeaeaeaea5deaeaea88eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea53eaeaeaeaea53eaea4cea4ceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0feaeaeaeaeaeaea53ea4ceaeaeaeaeaeaeaea8beaeaea9aea9beaeaeaeaeaead9ea5deae6ea88".toUTF8,
  "96eaeaeaeaeaeaeaeaea08eaeaea0dea2fea2d2feaeaeaeaea2fea40ea2d4b2feaea40ea524beaeaeaea40ea2dea2deaea2f0dea4b2f2f2feaeaeaea52526beaeaea9040eaea6e6e985252ea4b08eaeaaceaeaea520dea2feaea76eaeaea909040ea9898524b4beaeacb8aeaac90ea2de198a22feaeaeaeaeaeaeaeaeaea0deaeaea40ea52ea7652eaeaeaeaeaeaeaeaeaea0feaeaea53ea56ea5d56eaeaea082feaea0dea2f08ea40ea0d4b2fea2d2feaeaea3091eaeaeaeaeaeaeaeaeaeaea0deaeaeaeaeaeaea0f080d2f08eaeaeaeaeaeaea40eaeaeaea0d40520deaeaea4c0f53560feaeaeaea2d766e2d34627234eaeaeaeaea30ea40ea2d4c34eaea40ea534ceaeaeaea40ea2dea2deaea300dea4c34340feaeaeaea53536ceaeaea7b40eaea5d5d836262ea4c08eaeaafeaeaea530dea0feaea76eaeaea8b7b40ea9a8353884ceaea8b8aead98bea2d9b9a9b34".toUTF8,
  "9beaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea54eaeaeaeaea54eaea4cea4ceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea10eaeaeaeaeaeaea54ea4ceaeaeaeaeaeaeaea8eeaeaea9aea99eaeaeaeaeaead9ea5feae3ea87eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea10eaeaea54ea4cea5f87eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea10eaeaeaeaeaeaeaeaeaeaeaeaeaeaea54eaeaeaeaeaeaea57eaeaeaeaeaeaea5feaeaea57eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea54eaeaeaeaea54eaea57ea57eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea10eaeaeaeaeaeaea54ea57eaeaeaeaeaeaeaea8eeaeaea93ea9deaeaeaeaeaeadbea5fea9dea57".toUTF8,
  "94eaea020deaea06ea0802ea0bea062f08ea0b2f0d0d0d2d2f0dea0bea0b2f2fea400b2f0d2fea4eea400bea26ea0bea520d064b2f2f2f084040522f0d0d5beaea5b400b6b5b2d2d2f2f2fea2f00ea4e6b40ea520d064b088aea26ea909040400b98522f0d2f2fcbea8a4eac9040ea0b98524b2feaeaea0640eaea0bea0d06ea4eea0b520dea262feaeaea093beaea38ea0f09ea51ea38560fea3833020608000d0b0d062f0800400b52062f085b0b2f153830155deaeaea0beaeaea38060b0d06eaeaea1009380f0902060800eaeaea510b4e400beaeaea54060b0d0610544c1009380f09eaeaea420b262d0b103c3410383815383c15ea0bea0b1010ea380b3d3810ea4eea510bea26ea0bea54150657103710095138543d383842eaea5e380b5f4738383d3c3cea1000ea4e6951ea543806570974ea26ea696951380b86543d383710cfea744edb6951ea0b86545710".toUTF8,
  "97eaeaeaeaeaeaeaeaea0aeaeaea0eea10ea2e36eaeaeaeaea31ea43ea2e4c36eaea43ea544ceaeaeaea43ea2eea2eeaea310eea4c363610eaeaeaea54546ceaeaea7d43eaea5f5f846363ea4c0aeaeab0eaeaea540eea10eaea78eaeaea8e7d43ea9a8454874ceaea8e8dead98eea2e9a9a9936eaeaeaeaeaeaeaeaeaea0eeaeaea43ea54ea7863eaeaeaeaeaeaeaeaeaea32eaeaea55ea57ea6f73eaeaea0a31eaea0eea100aea43ea0e4c10ea2e36eaeaea3293eaeaeaeaeaeaeaeaeaeaea0eeaeaeaeaeaeaea320a0e100aeaeaeaeaeaeaea43eaeaeaea0e43540eeaeaea4d32555732eaeaeaea2e785f2e32555732eaeaeaeaea32ea43ea2e4d32eaea43ea554deaeaeaea43ea2eea2eeaea320eea4d323232eaeaeaea55556deaeaea9243eaea6f6f9d5555ea4d0aeaeab2eaeaea550eea32eaea78eaeaea929243ea9d9d554d4deaead18deab292ea2ee89da332".toUTF8,
  "95eaea0316eaea07ea0903ea0cea070f09ea0c0f383816383a16ea0cea0c0f0fea390c3b380fea4fea510cea27ea0cea531607560f330f095139533b383841eaea5c390c5d4538383b3a3aea0f00ea4f6751ea533807560975ea27ea676751390c82533b38330fcdea754fd76751ea0c8253560feaeaea0739eaea0cea3807ea4fea0c5338ea273aeaeaea0a31eaea0eea100aea43ea0e4c10ea2e3603070900160c38070f0900510c53070f09410c0f0e433d0e5feaeaea0ceaeaea0e070c3807eaeaea320a0e100a03070900eaeaea430c4f510ceaeaea55070c3807325557320a0e100aeaeaea600c27380c323237320e0e0e2e320eea0cea0c3232ea430c320e32ea4fea430cea27ea0cea550e074d3232320a434355320e0e60eaea60430c6d602e2e323232ea3200ea4f6d43ea550e074d0a8dea27ea929243430c9d55320e3232d1ea8d4fb29243ea0c9d554d32".toUTF8,
  "a1eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea48eaeaeaeaea48eaea65ea65eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea00eaeaeaeaeaeaea48ea65eaeaeaeaeaeaeaea6ceaeaea70ea70eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea00eaeaea48ea65eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea00eaeaeaeaeaeaeaeaeaeaeaeaeaeaea48eaeaeaeaeaeaea66eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea48eaeaeaeaea48eaea66ea66eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea00eaeaeaeaeaeaea48ea66eaeaeaeaeaeaeaea6ceaeaea71ea71".toUTF8,
  "94eaea080deaea0dea2f08ea28ea0d2f2fea1a2f0d2f2f2d2f2fea28ea282f2fea5b282f2f2fea68ea4028ea59ea28ea522f0d4b2f2f2f2f795b522f2f2f5beaea6b5b286b6e5b5b2f2f2fea2f00ea686b79ea522f0d4b2fcbea59ea9090795b2898522f2f4b2feaeaea0d40eaea28ea2f0dea68ea28522feaeaea0f3beaea3aea330fea5cea3a5633080d2f002f282f0d2f2f007928520d2f2f185c61186beaeaea28eaeaea3a0d282f0deaeaea360f3a330f080d2f00eaeaea5c28687928eaeaea630d282f0d366387360f3a330fea1a1e3a3a18454a18ea28ea283634ea5c28623a36ea68ea5c28ea59ea28ea63180d733666340f5c5c63623a3a50eaea6c5c286c6c4545624a4aea3600ea686c5cea633a0d730f8aea59ea6c6c5c5c289b63623a6636".toUTF8,
  "95eaea0a19eaea0eea100aea2aea0e3410ea1b1e3c3c19474a19ea2aea2a3434ea5e2a623c34ea6aea5e2aea5aea2aea62190e72346534105e5e62623c3c50eaea6c5e2a6c6c4747624a4aea3400ea6a6c5eea623c0e72108dea5aea6c6c5e5e2a9962623c6534eaeaea0e5eeaea2aea3c0eea6aea2a623ceaeaea3264eaea32ea3732ea7eea3288370a0e1000192a3c0e3410005e2a620e34100e433d326deaeaea2aeaeaea320e2a3c0eeaeaea32323237320a0e1000eaeaea7e2a6a5e2aeaeaea550e2a3c0e3255573232323732ea1b320e32322e3232ea2aea2a3232ea602a323232ea6aea432aea5aea2aea55320e4d323232327e605532323260eaea6d602a6d6f6060323232ea3200ea6a6d7eea55320e4d32d0ea5aea92927e602a9d5532324d32".toUTF8,
  "b5eaeaeaeaeaeaeaeaea09eaeaea38ea0fea3833eaeaeaeaea3bea51ea385633eaea51ea5356eaeaeaea51ea38ea38eaea3b38ea5633330feaeaeaea53536beaeaea6751eaea5d5d826161ea5609eaead7eaeaea5338ea0feaeaeaeaeaeaeaeaeaea38eaeaeaeaeaeaeaeaeaea10eaeaea093beaea38ea0f09eaeaea3dd9eaeaeaeaeaeaeaeaeaeaea38eaeaeaeaeaeaea1009380f09eaeaea38ea10ea3810eaeaeaeaea3dea51ea385737eaea51ea5457eaeaeaea51ea38ea38eaea3d38ea57103710eaeaeaea54545feaeaea6951eaea5f5f866464ea5709eaeadbeaeaea5438ea10".toUTF8,
  "b6eaeaeaeaeaeaeaeaea09eaeaea38ea0fea380feaeaeaeaea3bea51ea385633eaea51ea5356eaeaeaea51ea38ea38eaea3b38ea560f330feaeaeaea53535deaeaea6751eaea5d5d826161ea5609eaead7eaeaea5338ea0feaeaeaeaeaeaeaeaeaea38eaeaeaeaeaeaeaeaeaea10eaeaea093beaea38ea0f09eaeaea3dd9eaeaeaeaeaeaeaeaeaeaea38eaeaeaeaeaeaea1009380f09eaeaea38ea10ea3837eaeaeaeaea3dea51ea385737eaea51ea5457eaeaeaea51ea38ea38eaea3d38ea57373710eaeaeaea54546deaeaea6951eaea5f5f866464ea5709eaeadbeaeaea5438ea10".toUTF8,
  "b4eaeaeaeaeaeaeaeaea04eaeaea14ea0fea1733eaeaeaeaea23ea29ea173333eaea29ea3a33eaeaeaea29ea17ea17eaea2314ea3333330feaeaeaea3a3a6beaeaea5c29eaea5c5c616161ea3300eaea6beaeaea3a14ea0feaeaeaeaeaeaeaeaeaea14eaeaeaeaeaeaeaeaeaea10eaeaea0023eaea14ea0f00eaeaea246ceaeaeaeaeaeaeaeaeaeaea14eaeaeaeaeaeaea1004140f00eaeaea14ea10ea1737eaeaeaeaea24ea29ea173737eaea29ea3c37eaeaeaea29ea17ea17eaea2414ea37373710eaeaeaea3c3c6deaeaea5e29eaea5e5e646464ea3700eaea6deaeaea3c14ea10".toUTF8,
  "c6eaeaeaeaeaeaeaeaea0feaeaea3aea33ea4533eaeaeaeaea61ea5cea455633eaea5cea6156eaeaeaea5cea45ea45eaea613aea56333333eaeaeaea61616beaeaea6b5ceaea6b6b826161ea560feaeaeaeaeaeaeaeaeaeaeaeaea0f61eaeaea62eaeaeaeaea0feaeaea3aea36ea4536eaeaeaeaea62ea5cea457366eaea5cea6373eaeaeaea5cea45ea45eaea623aea73366636eaeaeaea63636ceaeaea6c5ceaea6c6c9b7171ea730f".toUTF8,
  "c7eaeaeaeaeaeaeaeaea10eaeaea3cea34ea4734eaeaeaeaea62ea5eea477265eaea5eea6272eaeaeaea5eea47ea47eaea623cea72346534eaeaeaea62626ceaeaea6c5eeaea6c6c997070ea7210eaeaeaeaeaeaeaeaeaeaeaeaea1062eaeaea64eaeaeaeaea10eaeaea3cea37ea4737eaeaeaeaea64ea5eea475737eaea5eea6457eaeaeaea5eea47ea47eaea643cea57373737eaeaeaea64646deaeaea6d5eeaea6d6d866464ea5710".toUTF8,
  "c5eaea0423eaea14ea0f04ea29ea14330fea17333a3a235c6123ea29ea173333ea5c29613a33ea89ea7a29ea58ea17ea812314983333330f7a5c81613a3a6beaea6b5c296b6b5c5c616161ea3300eaeaea145ceaeaea106304140f0023245e6224eaea14ea1004ea29ea143710ea17373c3c245e6424ea29ea173737ea5e29643c37ea89ea7c29ea58ea17ea8524149d373737107c5e85643c3c6deaea6d5e296d6d5e5e646464ea3700".toUTF8,
  "e4eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea62eaeaeaeaea62eaea70ea70eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea62eaeaeaeaea62eaea66ea66eaeaeaeaeaeaea".toUTF8,
  "ddeaea082feaea0dea2f08ea40ea0d4b2fea2d2f52522f6e522fea40ea2d4b2fea904098524bea8aea9040ea59ea2dea982f0da24b2f2f2f9090989852526beaeaea0d90eaeaea0f82080d2f082f307b9130eaea0dea0f08ea40ea0d4c0fea2d345353305d6230ea40ea2d4c34ea7b4083534cea8aea8b40ea59ea2dea9a300d9b4c66340f8b7b9a8353536c".toUTF8,
  "e5eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea63eaeaeaeaea63eaea65ea65eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea63eaeaeaeaea63eaea71ea71eaeaeaeaeaeaea".toUTF8,
  "ddeaea082feaea0dea2f00ea28ea0d2f2fea282f2f2f2f5b2f2fea28ea282f2fea5b282f2f2fea68ea7928ea59ea28ea522f0d4b2f2f2f2f795b522f2f2f6beaeaea0d5beaeaea0f61080d2f002f185c6118eaea0dea0f00ea28ea0d360fea28343a3a18454a18ea28ea283634ea5c28623a36ea68ea5c28ea59ea28ea63180d733666340f5c5c63623a3a6c".toUTF8,
  "deeaea0a31eaea0eea100aea43ea0e4c10ea2e365454315f6331ea43ea2e4c36ea7d4384544cea8dea8e43ea5aea2eea9a310e994c6536108e7d9a8454546ceaeaea0e7deaeaea32930a0e100a3132928632eaea0eea320aea43ea0e4d32ea2e325555326f5532ea43ea2e4d32ea92439d554dea8dea9243ea5aea2eea9d320ea34d32323292929d9d55556d".toUTF8,
  "deeaea0a19eaea0eea1000ea2aea0e3410ea2a343c3c19474a19ea2aea2a3434ea5e2a623c34ea6aea5e2aea5aea2aea62190e72346534105e5e62623c3c6ceaeaea0e5eeaeaea32640a0e10001932606432eaea0eea3200ea2aea0e3232ea2a32323232603232ea2aea2a3232ea602a323232ea6aea7e2aea5aea2aea55320e4d323232327e60553232326d".toUTF8,
  "eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea6ceaeaeaeaea6ceaea70ea70eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea6ceaeaeaeaea6ceaea71ea71eaeaeaeaeaeaea".toUTF8,
  "eaeaeaeaeaeaeaeaeaea0feaeaea3aea33ea5c33eaeaeaeaea61ea7aea5c9833eaea7aea8198eaeaeaea7aea5cea5ceaea613aea98333333eaeaeaea81816beaeaeaeaeaeaeaeaeaeaeaeaea0f61eaeaea62eaeaeaeaea0feaeaea3aea4cea5c66eaeaeaeaea62ea7aea5c9b66eaea7aea6c9beaeaeaea7aea5cea5ceaea623aea9b66664ceaeaeaea6c6ce0".toUTF8,
  "eaeaea082feaea0dea2f08ea40ea0d4b2fea2d2f52522f6e522fea40ea2d4b2fea904098524bea8aea9040ea59ea2dea982f0da24b2f2f2f9090989852526beaeaea0d90eaeaea0f82080d2f082f307b9130eaea0dea0f08ea40ea0d4c0fea2d345353305d6230ea40ea2d4c34ea7b4083534cea8aea8b40ea59ea2dea9a300d9b4c66340f8b7b9a8353536c".toUTF8,
  "eaeaeaeaeaeaeaeaeaea10eaeaea3cea4cea5e65eaeaeaeaea63ea7cea5e9965eaea7cea6c99eaeaeaea7cea5eea5eeaea633cea9965654ceaeaeaea6c6cdfeaeaeaeaeaeaeaeaeaeaeaeaea1063eaeaea64eaeaeaeaea10eaeaea3cea37ea5e37eaeaeaeaea64ea7cea5e9d37eaea7cea859deaeaeaea7cea5eea5eeaea643cea9d373737eaeaeaea85856d".toUTF8,
  "eaeaea093beaea38ea0f09ea51ea38560fea383353533b5d613bea51ea385633ea6751825356ea89ea8b51ea58ea38ea913b38985633330f8b67918253536beaeaea3867eaeaea108409380f093b3d69833deaea38ea1009ea51ea385710ea383754543d5f643dea51ea385737ea6951865457ea89ea8e51ea58ea38ea933d389d573737108e69938654546d".toUTF8,
  "eaeaea0a31eaea0eea100aea43ea0e4c10ea2e365454315f6331ea43ea2e4c36ea7d4384544cea8dea8e43ea5aea2eea9a310e994c6536108e7d9a8454546ceaeaea0e7deaeaea32930a0e100a3132928632eaea0eea320aea43ea0e4d32ea2e325555326f5532ea43ea2e4d32ea92439d554dea8dea9243ea5aea2eea9d320ea34d32323292929d9d55556d".toUTF8,
  "eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea81eaeaeaeaea81eaea98ea98eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea81eaeaeaeaea81eaea99ea99eaeaeaeaeaea".toUTF8,
  "eaeaeaeaeaeaeaeaeaea2feaeaea52ea4bea6e4beaeaeaeaea98ea90ea6ea24beaea90ea98a2eaeaeaea90ea6eea6eeaea9852eaa24b4b4beaeaeaea9898eaeaeaeaeaeaeaeaeaeaea2feaeaeaeaeaea2feaeaea52ea56ea6e72eaeaeaeaea91ea90ea6e9972eaea90ea9199eaeaeaea90ea6eea6eeaea9152ea99727256eaeaeaea9191".toUTF8,
  "eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea62eaeaeaeaea62eaea72ea72eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea62eaeaeaeaea62eaea88ea88eaeaeaeaeaea".toUTF8,
  "eaeaeaeaeaeaeaeaeaea0feaeaea53ea56ea5d56eaeaeaeaea82ea8bea5d9856eaea8bea9198eaeaeaea8bea5dea5deaea8253ea98565656eaeaeaea9191eaeaeaeaeaeaeaeaeaeaea0feaeaeaeaeaea0feaeaea53ea4cea5d4ceaeaeaeaea83ea8bea5d9b88eaea8bea9a9beaeaeaea8bea5dea5deaea8353ea9b4c884ceaeaeaea9a9a".toUTF8,
  "eaeaea082feaea0dea2f08ea40ea0d4b2fea2d2f52522f6e522fea40ea2d4b2fea904098524bea8aea9040ea59ea2dea982f0da24b2f2f2f909098985252eaeaea0deaeaea0f080d2f0830eaea0dea0f08ea40ea0d4c0fea2d345353305d6230ea40ea2d4c34ea7b4083534cea8aea8b40ea59ea2dea9a300d9b4c66340f8b7b9a835353".toUTF8,
  "eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea8feaeaeaeaea8feaea94ea94eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea8feaeaeaeaea8feaea95ea95eaeaeaeaeaea".toUTF8,
  "020608080d0b0d0d2f2f004028522f2f2f5b5b2f0d2f2f2d2f2f5b5b6b5b2f2f6b5b5b2f2f2f8a6879405b948f6e5b98522f2f4b2f2f2f2f795b522f2f2f060b0d0d09380f0f080d2f00180b380d100f005128542f3633425b653a3a18454a615e5b5f5b6565695c5b62616574685e5c5b948f5f5b8663612f73659465335c5c63626161".toUTF8,
  "eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea63eaeaeaeaea63eaea87ea87eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea63eaeaeaeaea63eaea73ea73eaeaeaeaeaea".toUTF8,
  "eaeaea082feaea0dea2f00ea28ea0d2f2fea282f2f2f2f5b2f2fea28ea282f2fea5b282f2f2fea68ea7928ea59ea28ea522f0d4b2f2f2f2f795b522f2f2feaeaea0deaeaea0f080d2f0018eaea0dea0f00ea28ea0d360fea28343a3a18454a18ea28ea283634ea5c28623a36ea68ea5c28ea59ea28ea63180d733666340f5c5c63623a3a".toUTF8,
  "eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea85eaeaeaeaea85eaea9bea9beaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea85eaeaeaeaea85eaea9dea9deaeaeaeaeaea".toUTF8,
  "eaeaeaeaeaeaeaeaeaea10eaeaea54ea4cea5f4ceaeaeaeaea84ea8eea5f9987eaea8eea9a99eaeaeaea8eea5fea5feaea8454ea994c874ceaeaeaea9a9aeaeaeaeaeaeaeaeaeaeaea10eaeaeaeaeaea10eaeaea54ea57ea5f57eaeaeaeaea86ea8eea5f9d57eaea8eea939deaeaeaea8eea5fea5feaea8654ea9d575757eaeaeaea9393".toUTF8,
  "eaeaea0423eaea14ea0f00ea29ea14330fea17333a3a235c6123ea29ea173333ea5c29613a33ea89ea7a29ea58ea17ea812314983333330f7a5c81613a3aeaeaea14eaeaea1004140f0024eaea14ea1000ea29ea143710ea17373c3c245e6424ea29ea173737ea5e29643c37ea89ea7c29ea58ea17ea8524149d373737107c5e85643c3c".toUTF8,
  "020608020d0b0d062f0800400b52062f085b0b2f0d0d0d2d2f0d5b0b6b0b2f2f6b400b2f0d2f8a4e79400b94266e0b98520d064b2f2f2f084040522f0d0d060b0d0609380f0902060800150b3806100900510b54061009420b10383815383c155e0b5f0b101069380b3d3810744e5e510b94265f0b8654150657103710095138543d3838".toUTF8,
  "eaeaeaeaeaeaeaeaeaea32eaeaea55ea57ea6f73eaeaeaeaea93ea92ea6f9b73eaea92ea939beaeaeaea92ea6fea6feaea9355ea9b737357eaeaeaea9393eaeaeaeaeaeaeaeaeaeaea32eaeaeaeaeaea32eaeaea55ea4dea6f4deaeaeaeaea9dea92ea6fa34deaea92ea9da3eaeaeaea92ea6fea6feaea9d55eaa34d4d4deaeaeaea9d9d".toUTF8,
  "eaeaea0a31eaea0eea100aea43ea0e4c10ea2e365454315f6331ea43ea2e4c36ea7d4384544cea8dea8e43ea5aea2eea9a310e994c6536108e7d9a845454eaeaea0eeaeaea320a0e100a32eaea0eea320aea43ea0e4d32ea2e325555326f5532ea43ea2e4d32ea92439d554dea8dea9243ea5aea2eea9d320ea34d32323292929d9d5555".toUTF8,
  "0307090a190c380e0f1000512a533234374160663c3c19474a645c605d606666675e60626466756a5c5e60958f5d608262643272669466375e5e62626464070c380e0a0e10320a0e10000e0c0e0e323200432a553232326060320e32322e323260606d6032326d60603232328d6a7e4360958f6f609d5532324d323232327e6055323232".toUTF8,
  "eaeaea0a19eaea0eea1000ea2aea0e3410ea2a343c3c19474a19ea2aea2a3434ea5e2a623c34ea6aea5e2aea5aea2aea62190e72346534105e5e62623c3ceaeaea0eeaeaea320a0e100032eaea0eea3200ea2aea0e3232ea2a32323232603232ea2aea2a3232ea602a323232ea6aea7e2aea5aea2aea55320e4d323232327e6055323232".toUTF8,
  "03070903160c38070f0900510c53070f09410c0f383816383a165c0c5d0c0f0f67390c3b380f754f5c510c95275d0c82531607560f330f095139533b3838070c38070a0e100a030709000e0c0e07320a00430c5507320a600c320e0e0e2e320e600c6d0c32326d430c320e328d4f7e430c95276f0c9d550e074d3232320a434355320e0e".toUTF8,
  "eaeaeaeaeaeaeaeaeaea0feaeaea53ea56ea5d56eaeaeaeaea82ea8bea5d9856eaea8bea9198eaeaeaea8bea5dea5deaea8253ea98565656eaeaeaeaeaeaeaeaeaeaea0feaeaeaeaeaea0feaeaea53ea4cea5d88eaeaeaeaea83ea8bea5d9b88eaea8bea9a9beaeaeaea8bea5dea5deaea8353ea9b88884c".toUTF8,
  "eaeaeaeaeaeaeaeaeaea0feaeaea3aea33ea5c33eaeaeaeaea61ea7aea5c9833eaea7aea8198eaeaeaea7aea5cea5ceaea613aea98333333eaeaeaeaeaeaeaeaeaeaea0feaeaeaeaeaea0feaeaea3aea4cea5c66eaeaeaeaea62ea7aea5c9b66eaea7aea6c9beaeaeaea7aea5cea5ceaea623aea9b66664c".toUTF8,
  "eaeaeaeaeaeaeaeaeaea10eaeaea54ea4cea5f87eaeaeaeaea84ea8eea5f9987eaea8eea9a99eaeaeaea8eea5fea5feaea8454ea9987874ceaeaeaeaeaeaeaeaeaeaea10eaeaeaeaeaea10eaeaea54ea57ea5f57eaeaeaeaea86ea8eea5f9d57eaea8eea939deaeaeaea8eea5fea5feaea8654ea9d575757".toUTF8,
  "eaeaeaeaeaeaeaeaeaea10eaeaea3cea4cea5e65eaeaeaeaea63ea7cea5e9965eaea7cea6c99eaeaeaea7cea5eea5eeaea633cea9965654ceaeaeaeaeaeaeaeaeaeaea10eaeaeaeaeaea10eaeaea3cea37ea5e37eaeaeaeaea64ea7cea5e9d37eaea7cea859deaeaeaea7cea5eea5eeaea643cea9d373737".toUTF8,
  "eaeaea093beaea38ea0f09ea51ea38560fea383353533b5d613bea51ea385633ea6751825356ea89ea8b51ea58ea38ea913b38985633330feaeaea38eaeaea1009380f093deaea38ea1009ea51ea385710ea383754543d5f643dea51ea385737ea6951865457ea89ea8e51ea58ea38ea933d389d57373710".toUTF8,
  "eaeaea093beaea38ea0f09ea51ea38560fea383353533b5d613bea51ea385633ea6751825356ea89ea8b51ea58ea38ea913b38985633330feaeaea38eaeaea1009380f093deaea38ea1009ea51ea385710ea383754543d5f643dea51ea385737ea6951865457ea89ea8e51ea58ea38ea933d389d57373710".toUTF8,
  "eaeaea1348eaea48ea6500ea6cea487065ea50656270706c7070ea6cea6c7070ead86c707070eaeaea48eaeaea661348650049eaea48ea6600ea6cea487166ea50666371716c7171ea6cea6c7171eada6c717171".toUTF8,
  "eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea".toUTF8,
  "eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea".toUTF8,
  "eaeaeaeaeaeaeaeaeaea1eeaeaea62ea70ea6c70eaeaeaeaea70eaeaeaeaeaeaeaeaea1eeaeaea62ea66ea6c71eaeaeaeaea71".toUTF8,
  "eaeaea0f61eaea3aea330fea7aea3a9833ea5c33818161908161eaea0f62eaea3aea4c0fea7aea3a9b4cea5c666c6c626c7162".toUTF8,
  "eaeaea082feaea0dea2f08ea40ea0d4b2fea2d2f52522f6e522feaea0830eaea0dea0f08ea40ea0d4c0fea2d345353305d6230".toUTF8,
  "eaeaeaeaeaeaeaeaeaea1feaeaea63ea65ea6c70eaeaeaeaea70eaeaeaeaeaeaeaeaea1feaeaea63ea71ea6c71eaeaeaeaea71".toUTF8,
  "eaeaeaeaeaeaeaeaeaea34eaeaea4aea65ea6c72eaeaeaeaea70eaeaeaeaeaeaeaeaea34eaeaea4aea66ea6c73eaeaeaeaea71".toUTF8,
  "eaeaea0f61eaea3aea330fea5cea3a5633ea45336161616b6161eaea0f62eaea3aea360fea5cea3a7336ea45666363626c7162".toUTF8,
  "eaeaea0f61eaea3aea330fea5cea3a5633ea45336161616b6161eaea0f62eaea3aea360fea5cea3a7336ea45666363626c7162".toUTF8,
  "eaeaea1063eaea3cea4c10ea7cea3c994cea5e656c6c636c7063eaea1064eaea3cea3710ea7cea3c9d37ea5e37858564928564".toUTF8,
  "eaeaea1062eaea3cea3410ea5eea3c7234ea47656262626c7062eaea1064eaea3cea3710ea5eea3c5737ea47376464646d6464".toUTF8,
  "eaeaea1062eaea3cea3410ea5eea3c7234ea47656262626c7062eaea1064eaea3cea3710ea5eea3c5737ea47376464646d6464".toUTF8,
  "eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea".toUTF8,
  "eaeaea0a31eaea0eea100aea43ea0e4c10ea2e365454315f6331eaea0a32eaea0eea320aea43ea0e4d32ea2e325555326f5532".toUTF8,
  "00000000000506000800000b050d0008000000000606000b0d00000000000507000a00000c050e000a000000000707000c0e00".toUTF8,
  "eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea".toUTF8,
  "eaeaeaeaeaeaeaeaeaea2feaeaea52ea4bea6e4beaeaeaeaeaeaeaeaeaeaeaea2feaeaea52ea56ea6e72eaeaea".toUTF8,
  "eaeaea2570eaea6cea7025eaaeea6cba70ea6c70e3e370eaea2571eaea6cea7125eaaeea6cbb71ea6c71e6e671".toUTF8,
  "eaeaeaeaeaeaeaeaeaea0feaeaea53ea56ea5d56eaeaeaeaeaeaeaeaeaeaeaea0feaeaea53ea4cea5d88eaeaea".toUTF8,
  "eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea".toUTF8,
  "eaeaeaeaeaeaeaeaeaea10eaeaea54ea4cea5f87eaeaeaeaeaeaeaeaeaeaeaea10eaeaea54ea57ea5f57eaeaea".toUTF8,
  "eaeaea093beaea38ea0f09ea51ea38560fea383353533beaea093deaea38ea1009ea51ea385710ea383754543d".toUTF8,
  "020608000d0b0d062f0800400b52062f085b0b2f0d0d0d060900150b3806100900510b54061009420b10383815".toUTF8,
  "eaeaeaeaeaeaeaeaeaea32eaeaea55ea57ea6f73eaeaeaeaeaeaeaeaeaeaeaea32eaeaea55ea4dea6f4deaeaea".toUTF8,
  "03070900160c38070f0900510c53070f09410c0f383816070a000e0c0e07320a00430c5507320a600c320e0e0e".toUTF8,
  "eaeaeaeaeaeaeaeaeaea33eaeaea81ea98ea9098eaeaeaeaeaeaeaeaea33eaeaea81ea99ea90e4".toUTF8,
  "eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea".toUTF8,
  "eaeaea2f2feaea2fea2f2fea79ea2f4b2fea5b4beaea2f61eaea2fea332fea79ea2f8733ea5b65".toUTF8,
  "eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea".toUTF8,
  "eaeaeaeaeaeaeaeaeaea4ceaeaea6cea99ea6c99eaeaeaeaeaeaeaeaea4ceaeaea6cea9bea6c9b".toUTF8,
  "eaeaeaeaeaeaeaeaeaea4ceaeaea6cea99ea6c99eaeaeaeaeaeaeaeaea4ceaeaea6cea9bea6c9b".toUTF8,
  "eaeaea0f82eaea53ea560fea8bea539856ea5d56eaea0f83eaea53ea4c0fea8bea539b4cea5d88".toUTF8,
  "eaeaea0f61eaea3aea330fea7aea3a9833ea5c33eaea0f62eaea3aea4c0fea7aea3a9b4cea5c66".toUTF8,
  "080d2f082f40520d4b2f089040980d4b2f6b2d2f0d0f083040530d4c0f088b409a0d4c0f6c2d34".toUTF8,
  "eaeaeaeaeaeaeaeaeaea37eaeaea85ea9bea92e5eaeaeaeaeaeaeaeaea37eaeaea85ea9dea929d".toUTF8,
  "eaeaea1084eaea54ea4c10ea8eea54994cea5f87eaea1086eaea54ea5710ea8eea549d57ea5f57".toUTF8,
  "eaeaea1063eaea3cea4c10ea7cea3c994cea5e65eaea1064eaea3cea3710ea7cea3c9d37ea5e37".toUTF8,
  "09380f093b515338560f098b519138560f6b38333810093d5154385710098e51933857106d3837".toUTF8,
  "eaeaea3264eaea32ea3732ea7eea328837ea6066eaea3232eaea32ea3232ea7eea324d32ea604d".toUTF8,
  "0a0e100a3143540e4c100a8e439a0e4c106c2e360e320a3243550e4d320a92439d0e4d326d2e32".toUTF8,
  "eaeaeaeaeaeaeaeaeaea70eaeaeae3eabaeaeaeaeaeaeaeaeaea70eaeaeae3eae9".toUTF8,
  "eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea".toUTF8,
  "eaeaea3398eaea81ea9833ea90ea81e198eaea3399eaea81ea9933ea90ea81e999".toUTF8,
  "eaeaea2f98eaea52ea4b2fea90ea52a24beaea2f91eaea52ea562fea90ea529956".toUTF8,
  "eaeaeaeaeaeaeaeaeaea71eaeaeae6eae9eaeaeaeaeaeaeaeaea71eaeaeae6eabb".toUTF8,
  "eaeaea4c9aeaea6cea994cead9ea6cba99eaea4c9beaea6cea9b4cead9ea6cbb9b".toUTF8,
  "0f53560f828b915398560fd78b98539856534c0f838b9a539b4c0fd98be6539b4c".toUTF8,
  "eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea".toUTF8,
  "080d2f002f282f0d2f2f007928520d2f2f0d0f0018283a0d360f005c28630d360f".toUTF8,
  "eaeaea379ceaea85ea9b37ea92ea85e99beaea379deaea85ea9d37ea92ea85e89d".toUTF8,
  "10544c10848e9a54994c10d98ee354994c545710868e93549d5710db8e9d549d57".toUTF8,
  "eaeaea3293eaea55ea5732ea92ea559b57eaea329deaea55ea4d32ea92ea55a34d".toUTF8,
  "0a0e1000192a3c0e3410005e2a620e34100e3200322a320e3232007e2a550e3232".toUTF8,
  "eaeaeaeaeaeaeaeaeaea56eaeaeaeaeaeaeaeaea56".toUTF8,
  "eaeaeaeaeaeaeaeaeaea33eaeaeaeaeaeaeaeaea33".toUTF8,
  "eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea".toUTF8,
  "eaeaea6570eaea70ea7065eaea6570eaea70eae465".toUTF8,
  "eaeaea2f2feaea2fea2f2feaea2f61eaea2fea332f".toUTF8,
  "eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea".toUTF8,
  "eaeaeaeaeaeaeaeaeaea4ceaeaeaeaeaeaeaeaea4c".toUTF8,
  "eaeaeaeaeaeaeaeaeaea4ceaeaeaeaeaeaeaeaea4c".toUTF8,
  "eaeaea0f82eaea53ea560feaea0f83eaea53ea4c0f".toUTF8,
  "eaeaea0f61eaea3aea330feaea0f62eaea3aea4c0f".toUTF8,
  "080d2f082f40520d4b2f080d0f083040530d4c0f08".toUTF8,
  "eaeaea6671eaea71eae466eaea6671eaea71ea7166".toUTF8,
  "13486500706c7048706500486600716c7148716600".toUTF8,
  "eaeaeaeaeaeaeaeaeaea57eaeaeaeaeaeaeaeaea57".toUTF8,
  "eaeaeaeaeaeaeaeaeaea37eaeaeaeaeaeaeaeaea37".toUTF8,
  "eaeaea1084eaea54ea4c10eaea1086eaea54ea5710".toUTF8,
  "eaeaea1063eaea3cea4c10eaea1064eaea3cea3710".toUTF8,
  "09380f093b515338560f093810093d515438571009".toUTF8,
  "09380f093b515338560f093810093d515438571009".toUTF8,
  "eaeaea3264eaea32ea3732eaea3232eaea32ea3232".toUTF8,
  "0a0e100a3143540e4c100a0e320a3243550e4d320a".toUTF8,
  "eaeaeaeaeaeaeaeaea".toUTF8,
  "eaeaeaeaeaeaeaeaea".toUTF8,
  "eaeaeaeaeaeaeaeaea".toUTF8,
  "eaeaea70b8eaea7099".toUTF8,
  "eaeaea5698eaea5699".toUTF8,
  "eaeaea3398eaea3399".toUTF8,
  "0f3a3365703a4c6570".toUTF8,
  "eaeaeaeaeaeaeaeaea".toUTF8,
  "eaeaeaeaeaeaeaeaea".toUTF8,
  "0f53560f82534c0f83".toUTF8,
  "0f3a330f613a4c0f62".toUTF8,
  "103c4c66713c376671".toUTF8,
  "13486500a1486600a1".toUTF8,
  "eaeaea719ceaea71b9".toUTF8,
  "134865007048660071".toUTF8,
  "eaeaeaeaeaeaeaeaea".toUTF8,
  "eaeaea579ceaea579d".toUTF8,
  "eaeaea379ceaea379d".toUTF8,
  "10544c108454571086".toUTF8,
  "103c4c10633c371064".toUTF8,
  "09380f093b3810093d".toUTF8,
  "eaeaeaeaeaeaeaeaea".toUTF8,
  "eaeaeaeaeaeaeaeaea".toUTF8,
  "0f3a3333613a4c3370".toUTF8,
  "103c4c37713c373764".toUTF8,
  "eaeaeaeaeaeaeaeaea".toUTF8,
  "000000000000000000".toUTF8,
  "eaeaeaeaeaeaeaeaea".toUTF8,
  "eaeaeaeaeaeaeaeaea".toUTF8,
  "eaeaea98e1eaea98e2".toUTF8,
  "eaeaea4be1eaea4b98".toUTF8,
  "eaeaeaa1e4eaeaa1e5".toUTF8,
  "eaeaea659aeaea65e5".toUTF8,
  "1e62706570626665e4".toUTF8,
  "eaeaea6570eaea65e4".toUTF8,
  "eaeaeaeaeaeaeaeaea".toUTF8,
  "eaeaea66e4eaea669b".toUTF8,
  "eaeaea4c9aeaea4c9b".toUTF8,
  "eaeaea4c9aeaea4c9b".toUTF8,
  "eaeaea2570eaea2571".toUTF8,
  "1e62701e7062661e71".toUTF8,
  "080d2f082f0d0f0830".toUTF8,
  "eaeaeaeaeaeaeaeaea".toUTF8,
  "1f636566e463716671".toUTF8,
  "eaeaea66e4eaea6671".toUTF8,
  "1f63651f7063711f71".toUTF8,
  "0f3a330f613a360f62".toUTF8,
  "eaeaea9de7eaea9de8".toUTF8,
  "103c3410623c371064".toUTF8,
  "eaeaea4d9deaea4de8".toUTF8,
  "0a0e100a310e320a32".toUTF8,
  "eaeaea70eaea70".toUTF8,
  "eaeaea70eaea70".toUTF8,
  "256c70a16c71a1".toUTF8,
  "eaeaea65eaea65".toUTF8,
  "1e627094626694".toUTF8,
  "eaeaea71eaea71".toUTF8,
  "eaeaea66eaea66".toUTF8,
  "256c70256c7125".toUTF8,
  "1e62701e62661e".toUTF8,
  "1f636595637195".toUTF8,
  "eaeaea71eaea71".toUTF8,
  "1f63651f63711f".toUTF8,
  "eaeaeaeaeaeaea".toUTF8,
  "eaeaeaeaeaeaea".toUTF8,
  "eaeaea98eaea98".toUTF8,
  "eaeaeaeaeaeaea".toUTF8,
  "eaeaeaeaeaeaea".toUTF8,
  "eaeaeaeaeaeaea".toUTF8,
  "33819870819970".toUTF8,
  "eaeaea56eaea56".toUTF8,
  "33819833819933".toUTF8,
  "2f524b2f52562f".toUTF8,
  "eaeaeaeaeaeaea".toUTF8,
  "eaeaea65eaea65".toUTF8,
  "eaeaea65eaea65".toUTF8,
  "33615633618733".toUTF8,
  "eaeaeaeaeaeaea".toUTF8,
  "eaeaeaeaeaeaea".toUTF8,
  "eaeaea66eaea66".toUTF8,
  "eaeaea4ceaea4c".toUTF8,
  "34627234628834".toUTF8,
  "0f53560f534c0f".toUTF8,
  "0f3a330f3a4c0f".toUTF8,
  "37859b71859d71".toUTF8,
  "358f94008f9500".toUTF8,
  "eaeaea66eaea66".toUTF8,
  "36638736637336".toUTF8,
  "eaeaeaeaeaeaea".toUTF8,
  "eaeaea9deaea9d".toUTF8,
  "eaeaea57eaea57".toUTF8,
  "37859b37859d37".toUTF8,
  "37648837645737".toUTF8,
  "10544c10545710".toUTF8,
  "103c4c103c3710".toUTF8,
  "09380f09381009".toUTF8,
  "32555732554d32".toUTF8
]
def nibble (b : UInt8) : Nat := if b.toNat ≤ 57 then b.toNat - 48 else b.toNat - 87
def decodeWitness (a : Array ByteArray) (i pos : Nat) : Fin 234 :=
  let b := a[i]!
  ⟨(16 * nibble b[2*pos]! + nibble b[2*pos+1]!) % 234, Nat.mod_lt _ (by decide)⟩
def witnessed (r : Row) (w : Fin 234) : Prop := good r ∨ rowLe (cert w) (cached (floorEmpty r))
instance (r : Row) (w : Fin 234) : Decidable (witnessed r w) := by unfold witnessed; infer_instance
theorem witness_sound {r : Row} {w : Fin 234} (h : witnessed r w) : Covered r := by
  cases h with
  | inl g => exact Or.inl g
  | inr h =>
    apply Or.inr
    exact List.any_eq_true.mpr ⟨w, mem_indices w, decide_eq_true h⟩
def parCheck (i : Fin 234) : Bool :=
  (indices.take (cutoff (parThresh i))).all (fun j => decide (witnessed (parallel (cert i) (cert j)) (decodeWitness parWit i.val j.val)))
theorem par_check_all : indices.all parCheck = true := by native_decide
theorem parallel_checked (i j : Fin 234) : Covered (parallel (cert i) (cert j)) := by
  by_cases h : j.val < cutoff (parThresh i)
  · have hh := List.all_eq_true.mp par_check_all i (mem_indices i)
    exact witness_sound (of_decide_eq_true (List.all_eq_true.mp hh j (mem_prefix j _ h)))
  · apply par_easy
    have hh := cutoff_valid (parThresh i) (by unfold parThresh; omega) j (by omega)
    unfold parThresh at hh
    omega
def introOffset (i j : Fin 234) : Nat := (indices.take j.val).foldl (fun n l => n + cutoff (introThresh i l)) 0
def introCheck (i : Fin 234) : Bool :=
  (indices.take (cutoff (52 - p0 i))).all (fun j =>
    let offset := introOffset i j
    (indices.take (cutoff (introThresh i j))).all (fun k => decide (witnessed (introduce (cert i) (cert j) (cert k)) (decodeWitness introWit i.val (offset+k.val)))))
theorem intro_check_all : indices.all introCheck = true := by native_decide
theorem introduce_checked (i j k : Fin 234) : Covered (introduce (cert i) (cert j) (cert k)) := by
  by_cases hj : j.val < cutoff (52 - p0 i)
  · by_cases hk : k.val < cutoff (introThresh i j)
    · have h1 := List.all_eq_true.mp intro_check_all i (mem_indices i)
      have h2 := List.all_eq_true.mp h1 j (mem_prefix j _ hj)
      exact witness_sound (of_decide_eq_true (List.all_eq_true.mp h2 k (mem_prefix k _ hk)))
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
theorem dominates (e : Expr) (h : admissible e) : ∃ i : Fin 234, rowLe (cert i) (eval e) := by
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
end ClusterLower
