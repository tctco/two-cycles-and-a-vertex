import Std
namespace CycleRigidity

/-- A finite cyclic word can be extended periodically to the naturals.
Here we isolate the exact period-three rigidity used by the extremizer proof. -/
theorem period_three_reduce (f : Nat → α)
    (period : ∀ i, f (i+3) = f i) (i : Nat) :
    f i = f (i % 3) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : i < 3
    · rw [Nat.mod_eq_of_lt small]
    · have h : i = (i-3)+3 := by omega
      calc
        f i = f (i-3) := (congrArg f h).trans (period _)
        _ = f ((i-3)%3) := ih _ (by omega)
        _ = f (i%3) := by
          have e : (i-3)%3 = i%3 := by omega
          rw [e]

theorem coprime_three_period_constant (f : Nat → α) (n : Nat)
    (hn : n % 3 ≠ 0) (p3 : ∀ i, f (i+3) = f i)
    (pn : ∀ i, f (i+n) = f i) :
    ∀ i j, f i = f j := by
  have hn0 : f (n%3) = f 0 := by
    calc
      f (n%3) = f n := (period_three_reduce f p3 n).symm
      _ = f 0 := by simpa using pn 0
  have hn1 : f ((1+n)%3) = f 1 := by
    calc
      f ((1+n)%3) = f (1+n) := (period_three_reduce f p3 _).symm
      _ = f 1 := pn 1
  have hn2 : f ((2+n)%3) = f 2 := by
    calc
      f ((2+n)%3) = f (2+n) := (period_three_reduce f p3 _).symm
      _ = f 2 := pn 2
  have h01 : f 0 = f 1 := by
    rcases (show n%3=1 ∨ n%3=2 by omega) with r | r
    · rw [r] at hn0
      exact hn0.symm
    · have e : (1+n)%3=0 := by omega
      rw [e] at hn1
      exact hn1
  have h02 : f 0 = f 2 := by
    rcases (show n%3=1 ∨ n%3=2 by omega) with r | r
    · have e : (2+n)%3=0 := by omega
      rw [e] at hn2
      exact hn2
    · rw [r] at hn0
      exact hn0.symm
  have all : ∀ k, f k = f 0 := by
    intro k
    rw [period_three_reduce f p3 k]
    rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with r | r | r
    · rw [r]
    · rw [r]; exact h01.symm
    · rw [r]; exact h02.symm
  intro i j
  exact (all i).trans (all j).symm

def word (a i : Nat) : Nat := if i < 3*a then i%3 else i-3*a

/-- Starts at cyclic distance at most two, and distinct. -/
def Short (m x y : Nat) : Prop :=
  x < m ∧ y < m ∧ x ≠ y ∧
  ((x ≤ y+2 ∧ y ≤ x+2) ∨ x+m ≤ y+2 ∨ y+m ≤ x+2)

theorem word_range (a m i : Nat) (hm : 3 ≤ m) (hi : i < 3*a+m) :
    word a i < m := by
  unfold word
  split <;> omega

/-- Repeat 012, append 0,...,m-1. Every pair of positions lying
at forward cyclic distance one or two maps to different close starts. -/
theorem word_short (a m i j d : Nat) (hm : 7 ≤ m)
    (hi : i < 3*a+m) (hj : j < 3*a+m)
    (hd : 1 ≤ d ∧ d ≤ 2)
    (step : j = i+d ∨ j+(3*a+m) = i+d) :
    Short m (word a i) (word a j) := by
  unfold Short
  refine ⟨word_range a m i (by omega) hi, word_range a m j (by omega) hj, ?_⟩
  unfold word
  rcases step with s | s
  · split <;> split <;> omega
  · split <;> split <;> omega


/-- Equality in the summed cycle constraints kills singleton rows. -/
theorem tight_score_no_singleton (s e n D : Nat)
    (bound : 2*s+3*e ≤ n*D)
    (optimal : 3*(s+2*e)=2*(n*D)) : s=0 ∧ 2*s+3*e=n*D := by
  omega

/-- After singleton rows vanish, tight local constraints force a uniform
integer edge count on cycles whose length is not divisible by three. -/
theorem tight_edge_uniform (e : Nat → Nat) (n D : Nat)
    (hn : n%3 ≠ 0) (pn : ∀ i, e (i+n) = e i)
    (tight : ∀ i, e i + e (i+1) + e (i+2) = D) :
    (∀ i, e i = e 0) ∧ D=3*e 0 := by
  have p3 : ∀ i, e (i+3) = e i := by
    intro i
    have h := tight i
    have h' := tight (i+1)
    have h1 : i+1+1=i+2 := by omega
    have h2 : i+1+2=i+3 := by omega
    rw [h1,h2] at h'
    omega
  have all := coprime_three_period_constant e n hn p3 pn
  exact ⟨fun i => all i 0, by
    have h := tight 0
    rw [all (0+1) 0, all (0+2) 0] at h
    omega⟩

#print axioms tight_score_no_singleton
#print axioms tight_edge_uniform
#print axioms coprime_three_period_constant
#print axioms word_short
end CycleRigidity
