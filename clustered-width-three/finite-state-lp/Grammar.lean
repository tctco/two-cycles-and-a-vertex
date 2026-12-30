import Lean
namespace FiniteClusterGrammar

structure Rule (S : Type) where
  head : S
  arity : Nat
  children : Fin arity → S
  size : Int
  gain : Int

def sumFn {n : Nat} (f : Fin n → Int) : Int :=
  (List.ofFn f).sum

theorem sumFn_mono {n : Nat} {f g : Fin n → Int}
    (h : ∀ i, f i ≤ g i) : sumFn f ≤ sumFn g := by
  induction n with
  | zero => simp [sumFn]
  | succ n ih =>
    rw [sumFn, sumFn, List.ofFn_succ, List.ofFn_succ]
    simp only [List.sum_cons]
    have ht := ih (f := fun i => f i.succ) (g := fun i => g i.succ) (fun i => h i.succ)
    have hh := h 0
    simp only [sumFn] at ht
    omega

inductive Deriv {S : Type} (allowed : Rule S → Prop) (z : S)
    (P Q : Int) : S → Int → Prop where
  | empty : Deriv allowed z P Q z 0
  | node (r : Rule S) (hr : allowed r)
      (scores : Fin r.arity → Int)
      (children : ∀ i, Deriv allowed z P Q (r.children i) (scores i)) :
      Deriv allowed z P Q r.head (sumFn scores + Q*r.gain - P*r.size)

theorem potential_sound {S : Type} {allowed : Rule S → Prop} {z : S}
    {P Q : Int} (L : S → Int) (hz : L z ≤ 0)
    (hr : ∀ r, allowed r →
      L r.head ≤ sumFn (fun i => L (r.children i)) + Q*r.gain-P*r.size)
    {s : S} {score : Int} (h : Deriv allowed z P Q s score) :
      L s ≤ score := by
  induction h with
  | empty => exact hz
  | node r har scores children ih =>
    have hm := sumFn_mono (f := fun i => L (r.children i)) (g := scores) ih
    have hh := hr r har
    omega

theorem root_sound {S : Type} {allowed : Rule S → Prop} {z : S}
    {P Q k : Int} (L bonus : S → Int) (hz : L z ≤ 0)
    (hr : ∀ r, allowed r →
      L r.head ≤ sumFn (fun i => L (r.children i)) + Q*r.gain-P*r.size)
    (hb : ∀ s, 0 ≤ L s + Q*bonus s - P*k)
    {s : S} {score : Int} (h : Deriv allowed z P Q s score) :
      0 ≤ score + Q*bonus s - P*k := by
  have hp := potential_sound L hz hr h
  have hh := hb s
  omega

-- Arithmetic counterpart of the clipping argument:
-- replacing an inferior interior by an unconstrained optimum, while removing
-- at most b boundary vertices, strictly increases the global solution.
theorem clipping_improves (outside inside free boundary : Nat)
    (h : inside + boundary < free) (hbo : boundary ≤ outside) :
    outside + inside < outside - boundary + free := by omega

-- An introduction increments the unrestricted free optimum by 0 or 1,
-- assuming its best false/true branches have the stated bounds.
theorem free_increment (a b : Int) (ha : a = 0) (hb : b ≤ 1) :
    max a b = 0 ∨ max a b = 1 := by omega


theorem nat_least (p : Nat → Prop) (h : ∃ n, p n) :
    ∃ n, p n ∧ ∀ m, p m → n ≤ m := by
  classical
  rcases h with ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ m, m < n ∧ p m
    · rcases hlt with ⟨m, hm, hp⟩
      exact ih m hm hp
    · refine ⟨n, hn, ?_⟩
      intro m hp
      exact Nat.le_of_not_gt (fun hm => hlt ⟨m, hm, hp⟩)

theorem int_least (p : Int → Prop) (lower : Int)
    (h : ∃ x, p x) (hb : ∀ x, p x → lower ≤ x) :
    ∃ x, p x ∧ ∀ y, p y → x ≤ y := by
  let pp : Nat → Prop := fun n => p (lower + (n : Int))
  have hpp : ∃ n, pp n := by
    rcases h with ⟨x, hx⟩
    have hh := hb x hx
    refine ⟨(x-lower).toNat, ?_⟩
    dsimp [pp]
    have he : lower + ((x-lower).toNat : Int) = x := by omega
    rwa [he]
  rcases nat_least pp hpp with ⟨n, hn, hmin⟩
  refine ⟨lower + (n : Int), hn, ?_⟩
  intro y hy
  have hh := hb y hy
  have he : lower + ((y-lower).toNat : Int) = y := by omega
  have hpy : pp (y-lower).toNat := by dsimp [pp]; rwa [he]
  have hnm := hmin ((y-lower).toNat) hpy
  omega

theorem potential_complete {S : Type} {allowed : Rule S → Prop} {z : S}
    {P Q k : Int} (bonus : S → Int)
    (reachable : ∀ s, ∃ score, Deriv allowed z P Q s score)
    (root_nonnegative : ∀ s score, Deriv allowed z P Q s score →
      0 ≤ score+Q*bonus s-P*k) :
    ∃ L : S → Int, L z ≤ 0 ∧
      (∀ r, allowed r →
        L r.head ≤ sumFn (fun i => L (r.children i))+Q*r.gain-P*r.size) ∧
      (∀ s, 0 ≤ L s+Q*bonus s-P*k) := by
  classical
  have hs : ∀ s, ∃ score, Deriv allowed z P Q s score ∧
      ∀ other, Deriv allowed z P Q s other → score ≤ other := by
    intro s
    apply int_least (fun score => Deriv allowed z P Q s score) (P*k-Q*bonus s)
    · exact reachable s
    · intro score hd
      have hh := root_nonnegative s score hd
      omega
  let L : S → Int := fun s => Classical.choose (hs s)
  have hder : ∀ s, Deriv allowed z P Q s (L s) :=
    fun s => (Classical.choose_spec (hs s)).1
  have hmin : ∀ s score, Deriv allowed z P Q s score → L s ≤ score :=
    fun s => (Classical.choose_spec (hs s)).2
  refine ⟨L, hmin z 0 Deriv.empty, ?_, ?_⟩
  · intro r hr
    exact hmin r.head _ (Deriv.node r hr (fun i => L (r.children i))
      (fun i => hder (r.children i)))
  · intro s
    exact root_nonnegative s (L s) (hder s)

theorem potential_iff {S : Type} {allowed : Rule S → Prop} {z : S}
    {P Q k : Int} (bonus : S → Int)
    (reachable : ∀ s, ∃ score, Deriv allowed z P Q s score) :
    (∃ L : S → Int, L z ≤ 0 ∧
      (∀ r, allowed r →
        L r.head ≤ sumFn (fun i => L (r.children i))+Q*r.gain-P*r.size) ∧
      (∀ s, 0 ≤ L s+Q*bonus s-P*k)) ↔
      (∀ s score, Deriv allowed z P Q s score → 0 ≤ score+Q*bonus s-P*k) := by
  constructor
  · rintro ⟨L,hz,hr,hb⟩ s score hd
    exact root_sound L bonus hz hr hb hd
  · exact potential_complete bonus reachable

#print axioms potential_sound
#print axioms root_sound
#print axioms potential_complete
#print axioms potential_iff
#print axioms clipping_improves
end FiniteClusterGrammar
