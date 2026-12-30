import Std
set_option maxHeartbeats 0
namespace FiveUpper
abbrev Row := Nat → Int
abbrev Spec := Array (Nat × Nat)
abbrev Table := Array (List (Nat × Nat))
def pop (m : Nat) : Nat := (List.range 4).foldl (fun a i => a + if m.testBit i then 1 else 0) 0
def spec (k : Nat) : Spec := Id.run do
  let mut out := #[]
  for m in [0:2^k] do
    for b in [0:if m=0 then 1 else 6-pop m] do
      out := out.push (m,b)
  return out
def rs := spec 3
def bs := spec 4
def ix (s : Spec) (m b : Nat) : Nat := s.toList.idxOf (m,b)
def permMap (p : List Nat) : Array Nat :=
  let s := spec p.length
  s.map fun (m,b) => ix s ((List.range p.length).foldl (fun a j =>
      a + if m.testBit j then 2^(p[j]!) else 0) 0) b
def perm (p : List Nat) (r : Row) : Row := let mp := permMap p; fun i => r (mp[i]!)
def projMask (m j : Nat) : Nat := m % (2^j) + (m/(2^(j+1)))*(2^j)
def projMap (j : Nat) : Array Nat := bs.map fun (m,b) =>
  let a := projMask m j
  ix rs a (if a==0 then 0 else b)
def proj (j : Nat) (r : Row) : Row := let mp := projMap j; fun i => r (mp[i]!)
def mkTerms (s : Spec) : Table := s.map fun (m,b) =>
  (List.range (b+1)).flatMap fun a => (List.range (b-a+1)).map fun d => (ix s m a, ix s m d)
def rootTerms := mkTerms rs
def bagTerms := mkTerms bs
def introTerms : Table := rs.map fun (m,b) =>
  (List.range 2).filterMap fun v =>
     if m==0 then some (ix bs (m+8*v) (if v==0 then 0 else 4),v)
     else if v<=b then some (ix bs (m+8*v) (b-v),v) else none
def evalMax {α : Type} [Inhabited α] (ts : List α) (f : α → Int) : Int :=
  ts.foldl (fun a j => max a (f j)) (f (ts.headD default))
theorem max_shift (a b t : Int) : max (a+t) (b+t) = max a b + t := by
  by_cases h : a≤b
  · rw [Int.max_eq_right (by omega : a+t≤b+t), Int.max_eq_right h]
  · have h' : b≤a := by omega
    rw [Int.max_eq_left (by omega : b+t≤a+t), Int.max_eq_left h']
theorem fold_shift {α : Type} (ts : List α) (f : α → Int) (a t : Int) :
    ts.foldl (fun z j => max z (f j+t)) (a+t) =
      ts.foldl (fun z j => max z (f j)) a + t := by
  induction ts generalizing a with
  | nil => rfl
  | cons h ts ih =>
    simp only [List.foldl_cons, max_shift]
    exact ih (max a (f h))
theorem eval_shift {α : Type} [Inhabited α] (ts : List α) (f : α → Int) (t : Int) :
    evalMax ts (fun j => f j+t) = evalMax ts f+t := by
  unfold evalMax
  exact fold_shift ts f (f (ts.headD default)) t
def rawMerge (tab : Table) (r s : Row) : Row := fun i =>
  evalMax tab[i]! fun (u,v) => r u + s v
def intro (r : Row) : Row := fun i => evalMax introTerms[i]! fun (u,v) => r u + Int.ofNat v
def pair (r s : Row) : Row := rawMerge bagTerms (proj 0 r) (proj 1 s)
def addThird (r s : Row) : Row := intro (rawMerge bagTerms r (proj 2 s))
def par (r s : Row) : Row := rawMerge rootTerms r s
def shift (r : Row) (t : Int) : Row := fun i => r i+t
theorem perm_shift (p : List Nat) (r : Row) (t : Int) :
    perm p (shift r t) = shift (perm p r) t := rfl
theorem proj_shift (j : Nat) (r : Row) (t : Int) :
    proj j (shift r t) = shift (proj j r) t := rfl
theorem merge_l (tab : Table) (r s : Row) (t : Int) :
    rawMerge tab (shift r t) s = shift (rawMerge tab r s) t := by
  funext i
  simp only [rawMerge, shift]
  calc
    evalMax tab[i]! (fun j => r j.1+t+s j.2) =
       evalMax tab[i]! (fun j => r j.1+s j.2+t) := by
         congr 1; funext j; omega
    _ = _ := eval_shift _ _ _
theorem merge_r (tab : Table) (r s : Row) (t : Int) :
    rawMerge tab r (shift s t) = shift (rawMerge tab r s) t := by
  funext i
  simp only [rawMerge, shift, Int.add_assoc]
  simpa [Int.add_assoc] using (eval_shift tab[i]! (fun j : Nat×Nat => r j.1+s j.2) t)
theorem intro_shift (r : Row) (t : Int) : intro (shift r t) = shift (intro r) t := by
  funext i
  simp only [intro, shift]
  calc
    evalMax introTerms[i]! (fun j => r j.1+t+Int.ofNat j.2) =
      evalMax introTerms[i]! (fun j => r j.1+Int.ofNat j.2+t) := by
        congr 1; funext j; omega
    _ = _ := eval_shift _ _ _
theorem pair_l (r s : Row) (t : Int) : pair (shift r t) s = shift (pair r s) t := by
  simp [pair,proj_shift,merge_l]
theorem pair_r (r s : Row) (t : Int) : pair r (shift s t) = shift (pair r s) t := by
  simp [pair,proj_shift,merge_r]
theorem third_l (r s : Row) (t : Int) : addThird (shift r t) s = shift (addThird r s) t := by
  simp [addThird,merge_l,intro_shift]
theorem third_r (r s : Row) (t : Int) : addThird r (shift s t) = shift (addThird r s) t := by
  simp [addThird,proj_shift,merge_r,intro_shift]
theorem par_l (r s : Row) (t : Int) : par (shift r t) s = shift (par r s) t := by simp [par, merge_l]
theorem par_r (r s : Row) (t : Int) : par r (shift s t) = shift (par r s) t := by simp [par, merge_r]
@[noinline] def cache (n : Nat) (r : Row) : Row :=
  let a := (Array.range n).map r
  fun i => a[i%n]!
theorem cache_formula (n : Nat) (h : 0<n) (r : Row) (i : Nat) : cache n r i = r (i%n) := by
  unfold cache
  have hi : i%n < n := Nat.mod_lt _ h
  rw [getElem!_pos _ _ (by simpa using hi)]
  simp
 theorem cache_shift (n : Nat) (h : 0<n) (r : Row) (t : Int) :
   cache n (shift r t) = shift (cache n r) t := by
   funext i
   rw [cache_formula n h]
   simp [shift, cache_formula n h]
theorem cache31 (r : Row) (t : Int) : cache 31 (shift r t) = shift (cache 31 r) t := cache_shift 31 (by decide) r t
theorem cache59 (r : Row) (t : Int) : cache 59 (shift r t) = shift (cache 59 r) t := cache_shift 59 (by decide) r t
def zero : Row := fun _ => 0

def g130 : Row := cache 59 (perm [0,1,2,3] (pair (perm [0,1,2] zero) (perm [0,1,2] zero)))
def g1 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [0,1,2] zero)))
def g131 : Row := cache 59 (perm [0,1,2,3] (pair (perm [0,1,2] zero) (perm [0,1,2] g1)))
def g2 : Row := cache 31 (perm [0,1,2] (par (perm [0,1,2] g1) (perm [0,1,2] g1)))
def g486 : Row := cache 59 (perm [0,1,2,3] (pair (perm [0,1,2] g2) (perm [0,1,2] g2)))
def g8 : Row := cache 31 (perm [2,0,1] (addThird (perm [0,1,2,3] g486) (perm [0,1,2] zero)))
def g21 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [1,2,0] g8)))
def g34 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [0,2,1] g21)))
def g90 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [1,2,0] g34)))
def g73 : Row := cache 31 (perm [1,0,2] (addThird (perm [0,1,2,3] g131) (perm [2,0,1] g90)))
def g102 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [1,2,0] g73)))
def g26 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g131) (perm [0,1,2] g102)))
def g24 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g131) (perm [0,2,1] g26)))
def g50 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [1,2,0] g24)))
def g78 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [0,2,1] g50)))
def g101 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g131) (perm [1,2,0] g78)))
def g56 : Row := cache 31 (perm [1,0,2] (addThird (perm [0,1,2,3] g131) (perm [2,1,0] g101)))
def g87 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [1,2,0] g56)))
def g83 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [1,2,0] g87)))
def g58 : Row := cache 31 (perm [1,0,2] (addThird (perm [0,1,2,3] g131) (perm [2,0,1] g83)))
def g53 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g131) (perm [1,2,0] g58)))
def g99 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [1,2,0] g53)))
def g6 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g131) (perm [0,2,1] g99)))
def g20 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [1,2,0] g6)))
def g55 : Row := cache 31 (perm [1,0,2] (addThird (perm [0,1,2,3] g131) (perm [2,1,0] g20)))
def g85 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [1,2,0] g55)))
def step0 (r : Row) : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g131) (perm [2,0,1] r)))
def step1 (r : Row) : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g131) (perm [0,2,1] r)))
def step2 (r : Row) : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [1,2,0] r)))
def step3 (r : Row) : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [0,2,1] r)))
def step4 (r : Row) : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g131) (perm [1,2,0] r)))
def step5 (r : Row) : Row := cache 31 (perm [1,0,2] (addThird (perm [0,1,2,3] g131) (perm [2,1,0] r)))
def step6 (r : Row) : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [0,2,1] r)))
def step7 (r : Row) : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [1,2,0] r)))
def step8 (r : Row) : Row := cache 31 (perm [1,0,2] (addThird (perm [0,1,2,3] g131) (perm [2,0,1] r)))
def step9 (r : Row) : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g131) (perm [1,2,0] r)))
def step10 (r : Row) : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [1,2,0] r)))
def step11 (r : Row) : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g131) (perm [0,2,1] r)))
def step12 (r : Row) : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [1,2,0] r)))
def step13 (r : Row) : Row := cache 31 (perm [1,0,2] (addThird (perm [0,1,2,3] g131) (perm [2,1,0] r)))
def step14 (r : Row) : Row := cache 59 (perm [0,1,2,3] (pair (perm [0,1,2] zero) (perm [1,0,2] r)))
def step15 (r : Row) : Row := cache 31 (perm [0,2,1] (addThird (perm [0,1,3,2] r) (perm [0,1,2] zero)))
def pump (r : Row) : Row := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (r))))))))))))))))
theorem pump_shift (r : Row) (t : Int) : pump (shift r t) = shift (pump r) t := by
  simp [pump, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13, step14, step15, perm_shift, pair_l, pair_r, third_l, third_r, par_l, par_r, cache31, cache59]
#print axioms pump_shift
end FiveUpper


