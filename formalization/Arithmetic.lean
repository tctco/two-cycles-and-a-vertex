import Std

namespace TwoFifths

/-- The numerical last step of the 2/5 lower bound, given an independent
    part of size i and a forest part of size f with a cluster of size c. -/
theorem lower_bound_arithmetic (n i f c : Nat)
    (hp : i + f = n) (hf : 2*f ≤ 3*c) :
    2*n ≤ 5*max i c := by
  have hi : i ≤ max i c := Nat.le_max_left i c
  have hc : c ≤ max i c := Nat.le_max_right i c
  omega

/-- A local block record used in the repeating-family upper bound. The
    active flag represents joint membership of the block's a and z. -/
structure Block where
  count : Nat
  active : Bool
  deriving DecidableEq

def credit (b : Block) : Nat := if b.active then 1 else 0

def total : List Block → Nat
  | [] => 0
  | b :: bs => b.count + total bs

/-- Local constraints include the link to the following block. The terminal
    block has no successor (credit zero). -/
def localOK : List Block → Prop
  | [] => True
  | [b] => b.count ≤ 2 + credit b
  | b :: next :: bs =>
      b.count + credit next ≤ 2 + credit b ∧ localOK (next :: bs)

theorem telescoping (b : Block) (bs : List Block)
    (h : localOK (b :: bs)) :
    total (b :: bs) ≤ 2*(b :: bs).length + credit b := by
  induction bs generalizing b with
  | nil =>
      simpa [localOK, total] using h
  | cons next bs ih =>
      have hlocal : b.count + credit next ≤ 2 + credit b ∧
          localOK (next :: bs) := h
      have htail := ih next hlocal.2
      simp only [total, List.length_cons] at *
      omega

theorem upper_bound_arithmetic (b : Block) (bs : List Block)
    (h : localOK (b :: bs)) (hbase : b.active = false) :
    total (b :: bs) ≤ 2*(b :: bs).length := by
  have h' := telescoping b bs h
  simpa [credit, hbase] using h'

#print axioms lower_bound_arithmetic
#print axioms upper_bound_arithmetic
end TwoFifths
