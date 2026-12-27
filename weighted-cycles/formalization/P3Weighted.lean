import Std
namespace P3Weighted

variable {V : Type}

def Cluster (e : V → V → Bool) (p : V → Bool) : Prop :=
  ∀ x y z, p x = true → p y = true → p z = true →
    e x y = true → e y z = true → e x z = true

def near (i j : Nat) : Prop := i ≤ j+1 ∧ j ≤ i+1

-- Reflexive adjacency on the first factor. The row domain may be a path
-- of any finite length; only the specified rows are used in the lemma.
def ProductCluster (e : V → V → Bool) (s : Nat → V → Bool) : Prop :=
  ∀ i j k x y z, s i x = true → s j y = true → s k z = true →
    e x y = true → e y z = true → near i j → near j k →
    e x z = true ∧ near i k

def pairUnion (s : Nat → V → Bool) (i : Nat) (x : V) : Bool :=
  s i x || s (i+1) x

theorem choose_row (s : Nat → V → Bool) (i : Nat) (x : V)
    (h : pairUnion s i x = true) :
    ∃ j, (j=i ∨ j=i+1) ∧ s j x = true := by
  unfold pairUnion at h
  cases h0 : s i x with
  | true => exact ⟨i, Or.inl rfl, h0⟩
  | false =>
    simp [h0] at h
    exact ⟨i+1, Or.inr rfl, h⟩

theorem adjacent_union_cluster (e : V → V → Bool) (s : Nat → V → Bool)
    (h : ProductCluster e s) (i : Nat) :
    Cluster e (pairUnion s i) := by
  intro x y z hx hy hz hxy hyz
  obtain ⟨a,ha,hax⟩ := choose_row s i x hx
  obtain ⟨b,hb,hby⟩ := choose_row s i y hy
  obtain ⟨c,hc,hcz⟩ := choose_row s i z hz
  have hab : near a b := by unfold near; rcases ha with ha|ha <;> rcases hb with hb|hb <;> omega
  have hbc : near b c := by unfold near; rcases hb with hb|hb <;> rcases hc with hc|hc <;> omega
  exact (h a b c x y z hax hby hcz hxy hyz hab hbc).1

theorem no_three_same (e : V → V → Bool) (hr : ∀ x, e x x = true)
    (s : Nat → V → Bool) (h : ProductCluster e s) (i : Nat) (x : V) :
    ¬ (s i x = true ∧ s (i+1) x = true ∧ s (i+2) x = true) := by
  intro ⟨h0,h1,h2⟩
  have h01 : near i (i+1) := by unfold near; omega
  have h12 : near (i+1) (i+2) := by unfold near; omega
  have hh := (h i (i+1) (i+2) x x x h0 h1 h2 (hr x) (hr x) h01 h12).2
  unfold near at hh
  omega

def bit (b : Bool) : Nat := if b then 1 else 0

theorem bit_bound (a b c : Bool) (h : ¬ (a=true ∧ b=true ∧ c=true)) :
    bit a + bit b + bit c ≤ bit (a || b) + bit (b || c) := by
  cases a <;> cases b <;> cases c <;> simp_all [bit]

def score (w : V → Nat) (p : V → Bool) (vs : List V) : Nat :=
  (vs.map fun x => w x * bit (p x)).sum

theorem sum_three_bound (w : V → Nat) (a b c : V → Bool)
    (h : ∀ x, ¬ (a x=true ∧ b x=true ∧ c x=true)) (vs : List V) :
    score w a vs + score w b vs + score w c vs ≤
      score w (fun x => a x || b x) vs + score w (fun x => b x || c x) vs := by
  induction vs with
  | nil => simp [score]
  | cons x xs ih =>
    have hpoint := bit_bound (a x) (b x) (c x) (h x)
    have hmul := Nat.mul_le_mul_left (w x) hpoint
    simp only [Nat.mul_add] at hmul
    simp only [score,List.map_cons,List.sum_cons] at *
    omega

theorem p3_upper (e : V → V → Bool) (hr : ∀ x, e x x = true)
    (s : Nat → V → Bool) (h : ProductCluster e s)
    (w : V → Nat) (vs : List V) (cap : Nat)
    (upper : ∀ p, Cluster e p → score w p vs ≤ cap) (i : Nat) :
    score w (s i) vs + score w (s (i+1)) vs + score w (s (i+2)) vs ≤ 2*cap := by
  have hs := sum_three_bound w (s i) (s (i+1)) (s (i+2))
    (no_three_same e hr s h i) vs
  have h0 := upper (pairUnion s i) (adjacent_union_cluster e s h i)
  have h1 := upper (pairUnion s (i+1)) (adjacent_union_cluster e s h (i+1))
  change score w (fun x => s i x || s (i+1) x) vs ≤ cap at h0
  change score w (fun x => s (i+1) x || s (i+2) x) vs ≤ cap at h1
  omega

def alternate (p : V → Bool) (i : Nat) (x : V) : Bool :=
  if i=0 ∨ i=2 then p x else false

theorem alternate_cluster (e : V → V → Bool) (p : V → Bool)
    (h : Cluster e p) : ProductCluster e (alternate p) := by
  intro i j k x y z hi hj hk hxy hyz hij hjk
  unfold alternate at hi hj hk
  split at hi
  · split at hj
    · split at hk
      · rename_i qi qj qk
        have hrow : near i k := by
          unfold near at *
          rcases qi with qi|qi <;> rcases qj with qj|qj <;> rcases qk with qk|qk <;> omega
        exact ⟨h x y z hi hj hk hxy hyz,hrow⟩
      · contradiction
    · contradiction
  · contradiction

theorem p3_attained (e : V → V → Bool) (p : V → Bool)
    (h : Cluster e p) (w : V → Nat) (vs : List V) :
    ProductCluster e (alternate p) ∧
    score w (alternate p 0) vs + score w (alternate p 1) vs +
    score w (alternate p 2) vs = 2*score w p vs := by
  refine ⟨alternate_cluster e p h,?_⟩
  have h0 : alternate p 0=p := by funext x; simp [alternate]
  have h1 : alternate p 1=fun _=>false := by funext x; simp [alternate]
  have h2 : alternate p 2=p := by funext x; simp [alternate]
  have hz : score w (fun _=>false) vs=0 := by
    induction vs with
    | nil => rfl
    | cons x xs ih => simp [score,bit] at *; exact ih
  rw [h0,h1,h2,hz]
  omega

-- A periodic cyclic row relation, reflexive to include coincident
-- coordinates in the strong product.
def cycleNear (n i j : Nat) : Prop :=
  i % n = j % n ∨ (i+1) % n = j % n ∨ (j+1) % n = i % n

theorem mod_add_ne_small (n a k : Nat) (hk : 0 < k) (hkn : k<n) :
    (a+k)%n ≠ a%n := by
  intro h
  rw [Nat.add_mod, Nat.mod_eq_of_lt hkn] at h
  have hr := Nat.mod_lt a (by omega : 0<n)
  by_cases hb : a%n+k<n
  · rw [Nat.mod_eq_of_lt hb] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : a%n+k≥n)] at h
    rw [Nat.mod_eq_of_lt (by omega : a%n+k-n<n)] at h
    omega

theorem shift_near (n start i j : Nat) (h : near i j) :
    cycleNear n (start+i) (start+j) := by
  unfold near at h
  have casesIJ : i=j ∨ j=i+1 ∨ i=j+1 := by omega
  rcases casesIJ with hij|hij|hij
  · left; rw [hij]
  · right; left; rw [hij]; simp [Nat.add_assoc]
  · right; right; rw [hij]; simp [Nat.add_assoc]

theorem cycle_near_02_false (n a : Nat) (hn : n≥4) :
    ¬ cycleNear n a (a+2) := by
  intro h
  have h2 := mod_add_ne_small n a 2 (by omega) (by omega)
  have h1 := mod_add_ne_small n (a+1) 1 (by omega) (by omega)
  have h3 := mod_add_ne_small n a 3 (by omega) (by omega)
  rcases h with h|h|h
  · exact h2 h.symm
  · exact h1 h.symm
  · exact h3 h

theorem cycle_near_symm (n i j : Nat) (h : cycleNear n i j) :
    cycleNear n j i := by
  rcases h with h|h|h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem near_of_shift_cycle (n start i j : Nat) (hn : n≥4)
    (hi : i≤2) (hj : j≤2)
    (h : cycleNear n (start+i) (start+j)) : near i j := by
  by_cases hnot : near i j
  · exact hnot
  exfalso
  unfold near at hnot
  have hc : (i=0 ∧ j=2) ∨ (i=2 ∧ j=0) := by omega
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact cycle_near_02_false n start hn h
  · exact cycle_near_02_false n start hn (cycle_near_symm n _ _ h)

def CyclicProductCluster (n : Nat) (e : V → V → Bool)
    (s : Nat → V → Bool) : Prop :=
  ∀ i j k x y z, s i x = true → s j y = true → s k z = true →
    e x y = true → e y z = true → cycleNear n i j → cycleNear n j k →
    e x z = true ∧ cycleNear n i k

def restricted (s : Nat → V → Bool) (a i : Nat) (x : V) : Bool :=
  if i≤2 then s (a+i) x else false

theorem restricted_cluster (n : Nat) (e : V → V → Bool)
    (s : Nat → V → Bool) (a : Nat) (hn : n≥4)
    (hc : CyclicProductCluster n e s) :
    ProductCluster e (restricted s a) := by
  intro i j k x y z hi hj hk hxy hyz hij hjk
  have get (i : Nat) (x : V) (h : restricted s a i x=true) :
      i≤2 ∧ s (a+i) x=true := by
    unfold restricted at h
    split at h
    · exact ⟨by assumption,h⟩
    · contradiction
  obtain ⟨hi0,hi1⟩ := get i x hi
  obtain ⟨_,hj1⟩ := get j y hj
  obtain ⟨hk0,hk1⟩ := get k z hk
  obtain ⟨he,hr⟩ := hc (a+i) (a+j) (a+k) x y z hi1 hj1 hk1 hxy hyz
    (shift_near n a i j hij) (shift_near n a j k hjk)
  exact ⟨he, near_of_shift_cycle n a i k hn hi0 hk0 hr⟩

theorem single_row_cluster (n : Nat) (e : V → V → Bool)
    (s : Nat → V → Bool) (a : Nat) (hc : CyclicProductCluster n e s) :
    Cluster e (s a) := by
  intro x y z hx hy hz hxy hyz
  exact (hc a a a x y z hx hy hz hxy hyz (Or.inl rfl) (Or.inl rfl)).1

theorem cyclic_three_layer_bound (n : Nat) (e : V → V → Bool)
    (hr : ∀ x, e x x = true) (s : Nat → V → Bool)
    (hn : n≥4) (hc : CyclicProductCluster n e s)
    (w : V → Nat) (vs : List V) (cap : Nat)
    (upper : ∀ p, Cluster e p → score w p vs ≤ cap) (a : Nat) :
    score w (s a) vs + score w (s (a+1)) vs + score w (s (a+2)) vs ≤ 2*cap := by
  have h := p3_upper e hr (restricted s a) (restricted_cluster n e s a hn hc)
    w vs cap upper 0
  have h0 : restricted s a 0 = s a := by funext x; simp [restricted]
  have h1 : restricted s a 1 = s (a+1) := by funext x; simp [restricted]
  have h2 : restricted s a 2 = s (a+2) := by funext x; simp [restricted]
  simp only [Nat.zero_add] at h
  rw [h0,h1,h2] at h
  exact h

#print axioms cyclic_three_layer_bound
#print axioms single_row_cluster
#print axioms p3_upper
#print axioms p3_attained
end P3Weighted

