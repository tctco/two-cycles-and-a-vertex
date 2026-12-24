import TriangularPeriod

namespace TriangleCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def row (m : Nat) : List Point :=
  (List.range (m+1)).map (fun x : Nat => ((x : Int), (m : Int)-(x : Int)))

def triangle : Nat → List Point
  | 0 => [(0,0)]
  | m+1 => triangle m ++ row (m+1)

theorem mem_row (p : Point) (m : Nat) :
    p ∈ row m ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 = (m : Int) := by
  rcases p with ⟨x,y⟩
  simp only [row, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i,hi,hx,hy⟩
    omega
  · intro h
    refine ⟨x.toNat, ?_, ?_, ?_⟩ <;> omega

theorem mem_triangle (p : Point) (m : Nat) :
    p ∈ triangle m ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ (m : Int) := by
  induction m with
  | zero =>
    rcases p with ⟨x,y⟩
    simp only [triangle, List.mem_singleton, Prod.mk.injEq, Prod.fst, Prod.snd]
    omega
  | succ m ih =>
    simp only [triangle, List.mem_append, ih, mem_row]
    omega

theorem map_nodup {α β : Type} (xs : List α) (f : α → β)
    (h : ∀ a b, f a = f b → a = b) (hn : xs.Nodup) : (xs.map f).Nodup := by
  unfold List.Nodup at *
  exact List.Pairwise.map f (fun a b hn hab => hn (h a b hab)) hn

theorem row_nodup (m : Nat) : (row m).Nodup := by
  apply map_nodup
  · intro a b h
    have h' := congrArg Prod.fst h
    simp only [Prod.fst] at h'
    omega
  · exact List.nodup_range

theorem triangle_nodup (m : Nat) : (triangle m).Nodup := by
  induction m with
  | zero => simp [triangle]
  | succ m ih =>
    unfold triangle List.Nodup
    apply List.pairwise_append.mpr
    refine ⟨ih,row_nodup _,?_⟩
    intro a ha b hb he
    have H₁ := (mem_triangle a m).mp ha
    have H₂ := (mem_row b (m+1)).mp hb
    rw [he] at H₁
    omega

theorem row_length (m : Nat) : (row m).length = m+1 := by simp [row]

theorem triangle_length (m : Nat) : 2 * (triangle m).length = (m+1)*(m+2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    simp only [triangle, List.length_append, row_length, Nat.mul_add, Nat.add_mul] at *
    omega

def addPoint (p q : Point) : Point := (p.1+q.1, p.2+q.2)
def subPoint (p q : Point) : Point := (p.1-q.1, p.2-q.2)

theorem add_cancel (a b d : Point) (h : addPoint a d = addPoint b d) : a = b := by
  apply Prod.ext
  · have hh := congrArg Prod.fst h; simp [addPoint] at hh; exact hh
  · have hh := congrArg Prod.snd h; simp [addPoint] at hh; exact hh

theorem sub_add (a b : Point) : addPoint (subPoint a b) b = a := by
  apply Prod.ext <;> simp [subPoint,addPoint]

theorem add_sub (a b : Point) : subPoint (addPoint a b) b = a := by
  apply Prod.ext <;> simp [subPoint,addPoint]

theorem mem_map_add (xs : List Point) (p d : Point) :
    p ∈ xs.map (fun q => addPoint q d) ↔ subPoint p d ∈ xs := by
  rw [List.mem_map]
  constructor
  · rintro ⟨q,hq,he⟩; rw [← he,add_sub]; exact hq
  · intro h; exact ⟨subPoint p d,h,sub_add p d⟩

def padded (m : Nat) : List Point := (triangle (m+6)).map (fun q => addPoint q (-2,-2))

theorem mem_padded (p : Point) (m : Nat) :
    p ∈ padded m ↔ -2 ≤ p.1 ∧ -2 ≤ p.2 ∧ p.1+p.2 ≤ (m : Int)+2 := by
  simp only [padded, mem_map_add, mem_triangle, subPoint, Prod.fst, Prod.snd]
  omega

theorem padded_nodup (m : Nat) : (padded m).Nodup := by
  exact map_nodup _ _ (fun a b h => add_cancel a b _ h) (triangle_nodup _)

theorem padded_length (m : Nat) : 2 * (padded m).length = (m+7)*(m+8) := by
  simpa [padded,Nat.add_assoc] using triangle_length (m+6)

theorem padded_excess (m : Nat) : (padded m).length = (triangle m).length + 6*m+27 := by
  have h := padded_length m
  have g := triangle_length m
  simp only [Nat.mul_add,Nat.add_mul] at h g
  omega

/- Compare sums across two equal-length lists if every location where the
weight differs from a common background value occurs in both lists. -/
theorem count_unique {α : Type} [DecidableEq α] (xs : List α) (hn : xs.Nodup) (a : α) :
    xs.count a = if a ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    by_cases h : x = a
    · subst x
      simp [List.count_eq_zero_of_not_mem hn.1]
    · rw [List.count_cons_of_ne h, ih hn.2]
      simp [List.mem_cons, Ne.symm h]

theorem perm_same_set {α : Type} [DecidableEq α] (xs ys : List α) (hx : xs.Nodup) (hy : ys.Nodup)
    (h : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.Perm ys := by
  apply List.perm_iff_count.mpr
  intro a
  rw [count_unique xs hx, count_unique ys hy]
  by_cases ha : a ∈ xs
  · have hb := (h a).mp ha; simp [ha,hb]
  · have hb : a ∉ ys := fun hb => ha ((h a).mpr hb); simp [ha,hb]

theorem total_perm {α : Type} {xs ys : List α} (h : xs.Perm ys) (f : α → Nat) :
    total xs f = total ys f := by
  unfold total
  have p := h.map f
  have sum_perm : ∀ {l r : List Nat}, l.Perm r → l.sum = r.sum := by
    intro l r hp
    induction hp <;> simp_all [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  exact sum_perm p

theorem total_filter_base {α : Type} (xs : List α) (f : α → Nat) (b : Nat) :
    total xs f + b*(xs.filter (fun a => f a != b)).length =
      total (xs.filter (fun a => f a != b)) f + b*xs.length := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    by_cases h : f a = b <;> simp [total,List.filter_cons,h,Nat.mul_succ] at * <;> omega

theorem total_baseline_eq {α : Type} [DecidableEq α] (xs ys : List α) (f : α → Nat) (b : Nat)
    (hx : xs.Nodup) (hy : ys.Nodup) (hl : xs.length = ys.length)
    (hs : ∀ a, f a ≠ b → (a ∈ xs ↔ a ∈ ys)) :
    total xs f = total ys f := by
  let x := xs.filter (fun a => f a != b)
  let y := ys.filter (fun a => f a != b)
  have hp : x.Perm y := by
    apply perm_same_set _ _ (List.Pairwise.filter _ hx) (List.Pairwise.filter _ hy)
    intro a
    simp only [x,y,List.mem_filter, bne_iff_ne, beq_iff_eq]
    constructor
    · rintro ⟨hm,hn⟩; exact ⟨(hs a hn).mp hm,hn⟩
    · rintro ⟨hm,hn⟩; exact ⟨(hs a hn).mpr hm,hn⟩
  have hn := hp.length_eq
  have he := total_perm hp f
  have h1 := total_filter_base xs f b
  have h2 := total_filter_base ys f b
  change total xs f + b*x.length = total x f + b*xs.length at h1
  change total ys f + b*y.length = total y f + b*ys.length at h2
  rw [hn,he,hl] at h1
  omega

theorem total_map_comp {α β : Type} (xs : List α) (m : α → β) (f : β → Nat) :
    total (xs.map m) f = total xs (fun a => f (m a)) := by
  simp [total,List.map_map,Function.comp_def]

#print axioms padded_excess
#print axioms total_baseline_eq
end TriangleCertificate

namespace TriangleCertificate

def haloOne (m : Nat) (p : Point) : Prop :=
  -1 ≤ p.1 ∧ -1 ≤ p.2 ∧ p.1+p.2 ≤ (m : Int)+1

def unitStep (d : Point) : Prop :=
  -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1 ∧ -1 ≤ d.1+d.2 ∧ d.1+d.2 ≤ 1

def supportIn (c : Point → Bool) (m : Nat) : Prop :=
  ∀ p, c p = true → p ∈ triangle m

theorem halo_contains_original (p : Point) (m : Nat) (h : haloOne m p) :
    p ∈ padded m := by
  rw [mem_padded]
  unfold haloOne at h
  omega

theorem halo_contains_shifted (p d : Point) (m : Nat) (h : haloOne m p) (hd : unitStep d) :
    p ∈ (padded m).map (fun q => addPoint q d) := by
  rw [mem_map_add,mem_padded]
  simp only [subPoint, Prod.fst, Prod.snd]
  unfold haloOne at h
  unfold unitStep at hd
  omega

theorem empty_star (c : Point → Bool) (m : Nat) (p d : Point)
    (hs : supportIn c m) (ho : ¬haloOne m p) (hd : unitStep d) :
    c (addPoint d p) = false := by
  cases h : c (addPoint d p) with
  | false => rfl
  | true =>
    have hm := (mem_triangle _ m).mp (hs _ h)
    unfold haloOne at ho
    unfold unitStep at hd
    simp only [addPoint, Prod.fst, Prod.snd] at hm
    omega

theorem shift_shift (c : Point → Bool) (p d : Point) :
    shift (shift c p) d = shift c (addPoint p d) := by
  funext q
  simp [shift,addPoint,Int.add_assoc,Int.add_comm,Int.add_left_comm]

theorem near_shift_iff (a b d : Point) :
    near (addPoint a d) (addPoint b d) = true ↔ near a b = true := by
  simp [near,addPoint,Bool.or_eq_true,Bool.and_eq_true]
  omega

theorem shifted_cluster (c : Point → Bool) (p : Point) (hc : clusterColor c) :
    clusterColor (shift c p) := by
  intro a b d hab hbd had hne
  have he : near (addPoint a p) (addPoint d p) = false := by
    cases h : near (addPoint a p) (addPoint d p)
    · rfl
    · have hh := (near_shift_iff a d p).mp h; simp [had] at hh
  have hne' : addPoint a p ≠ addPoint d p := fun H => hne (add_cancel _ _ _ H)
  exact hc (addPoint a p) (addPoint b p) (addPoint d p)
    ((near_shift_iff a b p).mpr hab) ((near_shift_iff b d p).mpr hbd) he hne'

theorem padded_shift_total (m : Nat) (f : Point → Nat) (d : Point) (hd : unitStep d)
    (hf : ∀ p, ¬haloOne m p → f p = 3) :
    total (padded m) (fun p => f (addPoint p d)) = total (padded m) f := by
  rw [← total_map_comp]
  apply total_baseline_eq _ _ _ 3
    (map_nodup _ _ (fun a b h => add_cancel a b d h) (padded_nodup m)) (padded_nodup m)
  · simp
  · intro a ha
    have h : haloOne m a := by
      by_cases h : haloOne m a
      · exact h
      · exact False.elim (ha (hf a h))
    exact ⟨fun _ => halo_contains_original a m h, fun _ => halo_contains_shifted a d m h hd⟩

theorem out0_baseline (c : Point → Bool) (m : Nat) (p : Point) (hs : supportIn c m)
    (ho : ¬haloOne m p) : (out0 (mask (shift c p))).toNat = 3 := by
  have z0 := empty_star c m p ((0 : Int), (0 : Int)) hs ho (by unfold unitStep; decide)
  have z1 := empty_star c m p ((1 : Int), (0 : Int)) hs ho (by unfold unitStep; decide)
  have z2 := empty_star c m p ((0 : Int), (1 : Int)) hs ho (by unfold unitStep; decide)
  have z3 := empty_star c m p ((-1 : Int), (1 : Int)) hs ho (by unfold unitStep; decide)
  have z4 := empty_star c m p ((-1 : Int), (0 : Int)) hs ho (by unfold unitStep; decide)
  have z5 := empty_star c m p ((0 : Int), (-1 : Int)) hs ho (by unfold unitStep; decide)
  have z6 := empty_star c m p ((1 : Int), (-1 : Int)) hs ho (by unfold unitStep; decide)
  simp [addPoint] at z0 z1 z2 z3 z4 z5 z6
  simp only [out0, mask, BitVec.getLsb_ofBoolListLE, List.getD_cons_zero, List.getD_cons_succ, shift]
  simp [z0, z1, z2, z3, z4, z5, z6, weight]

theorem out1_baseline (c : Point → Bool) (m : Nat) (p : Point) (hs : supportIn c m)
    (ho : ¬haloOne m p) : (out1 (mask (shift c p))).toNat = 3 := by
  have z0 := empty_star c m p ((0 : Int), (0 : Int)) hs ho (by unfold unitStep; decide)
  have z1 := empty_star c m p ((1 : Int), (0 : Int)) hs ho (by unfold unitStep; decide)
  have z2 := empty_star c m p ((0 : Int), (1 : Int)) hs ho (by unfold unitStep; decide)
  have z3 := empty_star c m p ((-1 : Int), (1 : Int)) hs ho (by unfold unitStep; decide)
  have z4 := empty_star c m p ((-1 : Int), (0 : Int)) hs ho (by unfold unitStep; decide)
  have z5 := empty_star c m p ((0 : Int), (-1 : Int)) hs ho (by unfold unitStep; decide)
  have z6 := empty_star c m p ((1 : Int), (-1 : Int)) hs ho (by unfold unitStep; decide)
  simp [addPoint] at z0 z1 z2 z3 z4 z5 z6
  simp only [out1, mask, BitVec.getLsb_ofBoolListLE, List.getD_cons_zero, List.getD_cons_succ, shift]
  simp [z0, z1, z2, z3, z4, z5, z6, weight]

theorem out2_baseline (c : Point → Bool) (m : Nat) (p : Point) (hs : supportIn c m)
    (ho : ¬haloOne m p) : (out2 (mask (shift c p))).toNat = 3 := by
  have z0 := empty_star c m p ((0 : Int), (0 : Int)) hs ho (by unfold unitStep; decide)
  have z1 := empty_star c m p ((1 : Int), (0 : Int)) hs ho (by unfold unitStep; decide)
  have z2 := empty_star c m p ((0 : Int), (1 : Int)) hs ho (by unfold unitStep; decide)
  have z3 := empty_star c m p ((-1 : Int), (1 : Int)) hs ho (by unfold unitStep; decide)
  have z4 := empty_star c m p ((-1 : Int), (0 : Int)) hs ho (by unfold unitStep; decide)
  have z5 := empty_star c m p ((0 : Int), (-1 : Int)) hs ho (by unfold unitStep; decide)
  have z6 := empty_star c m p ((1 : Int), (-1 : Int)) hs ho (by unfold unitStep; decide)
  simp [addPoint] at z0 z1 z2 z3 z4 z5 z6
  simp only [out2, mask, BitVec.getLsb_ofBoolListLE, List.getD_cons_zero, List.getD_cons_succ, shift]
  simp [z0, z1, z2, z3, z4, z5, z6, weight]

theorem out3_baseline (c : Point → Bool) (m : Nat) (p : Point) (hs : supportIn c m)
    (ho : ¬haloOne m p) : (out3 (mask (shift c p))).toNat = 3 := by
  have z0 := empty_star c m p ((0 : Int), (0 : Int)) hs ho (by unfold unitStep; decide)
  have z1 := empty_star c m p ((1 : Int), (0 : Int)) hs ho (by unfold unitStep; decide)
  have z2 := empty_star c m p ((0 : Int), (1 : Int)) hs ho (by unfold unitStep; decide)
  have z3 := empty_star c m p ((-1 : Int), (1 : Int)) hs ho (by unfold unitStep; decide)
  have z4 := empty_star c m p ((-1 : Int), (0 : Int)) hs ho (by unfold unitStep; decide)
  have z5 := empty_star c m p ((0 : Int), (-1 : Int)) hs ho (by unfold unitStep; decide)
  have z6 := empty_star c m p ((1 : Int), (-1 : Int)) hs ho (by unfold unitStep; decide)
  simp [addPoint] at z0 z1 z2 z3 z4 z5 z6
  simp only [out3, mask, BitVec.getLsb_ofBoolListLE, List.getD_cons_zero, List.getD_cons_succ, shift]
  simp [z0, z1, z2, z3, z4, z5, z6, weight]

theorem out4_baseline (c : Point → Bool) (m : Nat) (p : Point) (hs : supportIn c m)
    (ho : ¬haloOne m p) : (out4 (mask (shift c p))).toNat = 3 := by
  have z0 := empty_star c m p ((0 : Int), (0 : Int)) hs ho (by unfold unitStep; decide)
  have z1 := empty_star c m p ((1 : Int), (0 : Int)) hs ho (by unfold unitStep; decide)
  have z2 := empty_star c m p ((0 : Int), (1 : Int)) hs ho (by unfold unitStep; decide)
  have z3 := empty_star c m p ((-1 : Int), (1 : Int)) hs ho (by unfold unitStep; decide)
  have z4 := empty_star c m p ((-1 : Int), (0 : Int)) hs ho (by unfold unitStep; decide)
  have z5 := empty_star c m p ((0 : Int), (-1 : Int)) hs ho (by unfold unitStep; decide)
  have z6 := empty_star c m p ((1 : Int), (-1 : Int)) hs ho (by unfold unitStep; decide)
  simp [addPoint] at z0 z1 z2 z3 z4 z5 z6
  simp only [out4, mask, BitVec.getLsb_ofBoolListLE, List.getD_cons_zero, List.getD_cons_succ, shift]
  simp [z0, z1, z2, z3, z4, z5, z6, weight]

theorem out5_baseline (c : Point → Bool) (m : Nat) (p : Point) (hs : supportIn c m)
    (ho : ¬haloOne m p) : (out5 (mask (shift c p))).toNat = 3 := by
  have z0 := empty_star c m p ((0 : Int), (0 : Int)) hs ho (by unfold unitStep; decide)
  have z1 := empty_star c m p ((1 : Int), (0 : Int)) hs ho (by unfold unitStep; decide)
  have z2 := empty_star c m p ((0 : Int), (1 : Int)) hs ho (by unfold unitStep; decide)
  have z3 := empty_star c m p ((-1 : Int), (1 : Int)) hs ho (by unfold unitStep; decide)
  have z4 := empty_star c m p ((-1 : Int), (0 : Int)) hs ho (by unfold unitStep; decide)
  have z5 := empty_star c m p ((0 : Int), (-1 : Int)) hs ho (by unfold unitStep; decide)
  have z6 := empty_star c m p ((1 : Int), (-1 : Int)) hs ho (by unfold unitStep; decide)
  simp [addPoint] at z0 z1 z2 z3 z4 z5 z6
  simp only [out5, mask, BitVec.getLsb_ofBoolListLE, List.getD_cons_zero, List.getD_cons_succ, shift]
  simp [z0, z1, z2, z3, z4, z5, z6, weight]


theorem total_zero_eq {α : Type} [DecidableEq α] (xs ys : List α) (f : α → Nat)
    (hx : xs.Nodup) (hy : ys.Nodup) (hs : ∀ a, f a ≠ 0 → (a ∈ xs ↔ a ∈ ys)) :
    total xs f = total ys f := by
  let x := xs.filter (fun a => f a != 0)
  let y := ys.filter (fun a => f a != 0)
  have hp : x.Perm y := by
    apply perm_same_set _ _ (List.Pairwise.filter _ hx) (List.Pairwise.filter _ hy)
    intro a
    simp only [x,y,List.mem_filter,bne_iff_ne,beq_iff_eq]
    constructor
    · rintro ⟨hm,hn⟩; exact ⟨(hs a hn).mp hm,hn⟩
    · rintro ⟨hm,hn⟩; exact ⟨(hs a hn).mpr hm,hn⟩
  have h1 : total xs f = total x f := by simpa [x] using total_filter_base xs f 0
  have h2 : total ys f = total y f := by simpa [y] using total_filter_base ys f 0
  rw [h1,h2]
  exact total_perm hp f

theorem finite_upper_aux (c : Point → Bool) (m : Nat) (hs : supportIn c m)
    (hc : clusterColor c) : total (padded m) (fun p => (centerDemand (mask (shift c p))).toNat) ≤ 24*(padded m).length := by
  have H := total_mono (padded m) (fun a => (centerDemand (mask (shift c a))).toNat + (in0 (mask (shift c a))).toNat + (in1 (mask (shift c a))).toNat + (in2 (mask (shift c a))).toNat + (in3 (mask (shift c a))).toNat + (in4 (mask (shift c a))).toNat + (in5 (mask (shift c a))).toNat) (fun a => 24 + (out0 (mask (shift c a))).toNat + (out1 (mask (shift c a))).toNat + (out2 (mask (shift c a))).toNat + (out3 (mask (shift c a))).toNat + (out4 (mask (shift c a))).toNat + (out5 (mask (shift c a))).toNat) (fun a _ => local_nat _ (mask_valid _ (shifted_cluster _ _ hc)))
  simp only [total_add,total_const] at H
  have E0 : total (padded m) (fun a => (in0 (mask (shift c a))).toNat) = total (padded m) (fun a => (out3 (mask (shift c a))).toNat) := by
    simp only [move0, shift_shift]
    exact padded_shift_total m (fun a => (out3 (mask (shift c a))).toNat) ((1 : Int), (0 : Int)) (by unfold unitStep; decide) (fun a h => out3_baseline c m a hs h)
  have E1 : total (padded m) (fun a => (in1 (mask (shift c a))).toNat) = total (padded m) (fun a => (out4 (mask (shift c a))).toNat) := by
    simp only [move1, shift_shift]
    exact padded_shift_total m (fun a => (out4 (mask (shift c a))).toNat) ((0 : Int), (1 : Int)) (by unfold unitStep; decide) (fun a h => out4_baseline c m a hs h)
  have E2 : total (padded m) (fun a => (in2 (mask (shift c a))).toNat) = total (padded m) (fun a => (out5 (mask (shift c a))).toNat) := by
    simp only [move2, shift_shift]
    exact padded_shift_total m (fun a => (out5 (mask (shift c a))).toNat) ((-1 : Int), (1 : Int)) (by unfold unitStep; decide) (fun a h => out5_baseline c m a hs h)
  have E3 : total (padded m) (fun a => (in3 (mask (shift c a))).toNat) = total (padded m) (fun a => (out0 (mask (shift c a))).toNat) := by
    simp only [move3, shift_shift]
    exact padded_shift_total m (fun a => (out0 (mask (shift c a))).toNat) ((-1 : Int), (0 : Int)) (by unfold unitStep; decide) (fun a h => out0_baseline c m a hs h)
  have E4 : total (padded m) (fun a => (in4 (mask (shift c a))).toNat) = total (padded m) (fun a => (out1 (mask (shift c a))).toNat) := by
    simp only [move4, shift_shift]
    exact padded_shift_total m (fun a => (out1 (mask (shift c a))).toNat) ((0 : Int), (-1 : Int)) (by unfold unitStep; decide) (fun a h => out1_baseline c m a hs h)
  have E5 : total (padded m) (fun a => (in5 (mask (shift c a))).toNat) = total (padded m) (fun a => (out2 (mask (shift c a))).toNat) := by
    simp only [move5, shift_shift]
    exact padded_shift_total m (fun a => (out2 (mask (shift c a))).toNat) ((1 : Int), (-1 : Int)) (by unfold unitStep; decide) (fun a h => out2_baseline c m a hs h)
  omega

/-- A finite triangular region D_m = {(x,y) ∈ Z² : x,y ≥ 0, x+y ≤ m}
has at most (4/9)|D_m| + O(m) selected vertices in an induced cluster graph.
The explicit integer bound below gives the asymptotic upper bound without
periodizing the finite coloring. -/
theorem finite_triangle_upper (c : Point → Bool) (m : Nat) (hs : supportIn c m)
    (hc : clusterColor c) :
    9 * total (triangle m) (fun p => if c p then 1 else 0) ≤
      4*(triangle m).length+24*m+108 := by
  have H := finite_upper_aux c m hs hc
  have Hsel := total_mono (padded m) (fun p => 54*(if c p then 1 else 0)) (fun p => (centerDemand (mask (shift c p))).toNat) (fun a _ => by
    have h := center_selected (shift c a)
    simpa [shift] using h)
  rw [total_mul] at Hsel
  have Hsame : total (triangle m) (fun p => if c p then 1 else 0) = total (padded m) (fun p => if c p then 1 else 0) := by
    apply total_zero_eq _ _ _ (triangle_nodup m) (padded_nodup m)
    intro a ha
    have h : c a = true := by
      cases h : c a <;> simp_all
    have htri := hs a h
    have hh := (mem_triangle a m).mp htri
    have hpad : a ∈ padded m := by rw [mem_padded]; omega
    exact ⟨fun _ => hpad, fun _ => htri⟩
  have Hsize := padded_excess m
  omega

#print axioms finite_triangle_upper
end TriangleCertificate

namespace TriangleCertificate

def restrictTriangle (m : Nat) (c : Point → Bool) : Point → Bool :=
  fun p => if p ∈ triangle m then c p else false

theorem restricted_support (m : Nat) (c : Point → Bool) :
    supportIn (restrictTriangle m c) m := by
  intro p hp
  by_cases h : p ∈ triangle m
  · exact h
  · simp [restrictTriangle,h] at hp

theorem restricted_cluster (m : Nat) (c : Point → Bool) (hc : clusterColor c) :
    clusterColor (restrictTriangle m c) := by
  intro a b d hab hbd had hneq
  have sub : ∀ p, restrictTriangle m c p = true → c p = true := by
    intro p hp
    by_cases h : p ∈ triangle m
    · simpa [restrictTriangle,h] using hp
    · simp [restrictTriangle,h] at hp
  cases h₁ : restrictTriangle m c a <;> cases h₂ : restrictTriangle m c b <;>
    cases h₃ : restrictTriangle m c d <;> simp [h₁,h₂,h₃]
  have H := hc a b d hab hbd had hneq
  simp [sub a h₁, sub b h₂, sub d h₃] at H

theorem finite_triangle_lower (m : Nat) :
    ∃ c : Point → Bool, supportIn c m ∧ clusterColor c ∧
      4*(triangle m).length ≤ 9*total (triangle m) (fun p => if c p then 1 else 0) := by
  let xs : List (Point × Nat) := (triangle m).map (fun p => (p,1))
  obtain ⟨r,_,hr⟩ := Triangular.weighted_four_ninths xs
  let c := restrictTriangle m (Triangular.translated r)
  refine ⟨c, restricted_support _ _, restricted_cluster _ _ (witness_cluster r), ?_⟩
  have hW : Triangular.totalWeight xs = (triangle m).length := by
    change total ((triangle m).map (fun p => (p,(1:Nat)))) Prod.snd = _
    rw [total_map_comp]
    simpa using total_const (triangle m) 1
  have hS : Triangular.translationScore xs r = total (triangle m) (fun p => if c p then 1 else 0) := by
    change total ((triangle m).map (fun p => (p,(1:Nat)))) (fun p => if Triangular.translated r p.1 then p.2 else 0) = _
    rw [total_map_comp]
    unfold total
    congr 1
    apply List.map_congr_left
    intro p hp
    simp [c,restrictTriangle,hp]
  rwa [hW,hS] at hr

/-- Explicit finite-domain two-sided bound, whose normalized gap vanishes
as m grows: 4|D_m| ≤ 9 max|S| ≤ 4|D_m|+24m+108. -/
theorem finite_triangle_sandwich (m : Nat) :
    (∃ c : Point → Bool, supportIn c m ∧ clusterColor c ∧
      4*(triangle m).length ≤ 9*total (triangle m) (fun p => if c p then 1 else 0)) ∧
    (∀ c : Point → Bool, supportIn c m → clusterColor c →
      9*total (triangle m) (fun p => if c p then 1 else 0) ≤
      4*(triangle m).length+24*m+108) :=
  ⟨finite_triangle_lower m, fun c hs hc => finite_triangle_upper c m hs hc⟩

#print axioms finite_triangle_lower
#print axioms finite_triangle_sandwich
end TriangleCertificate

namespace TriangleCertificate

/-- Normalized upper bound 4/9 + 1/(9k) on all sufficiently large D_m.
The integer statement avoids any dependency on an analysis library. -/
theorem finite_triangle_epsilon (c : Point → Bool) (m k : Nat) (hk : 0 < k)
    (hm : 264*k+1 ≤ m) (hs : supportIn c m) (hc : clusterColor c) :
    9*k*total (triangle m) (fun p => if c p then 1 else 0) ≤
      4*k*(triangle m).length+(triangle m).length := by
  have h1 : 24*m+108 ≤ 132*m := by omega
  have h2 : 2*(k*(24*m+108)) ≤ m*m := by
    calc
      2*(k*(24*m+108)) = (2*k)*(24*m+108) := by ac_rfl
      _ ≤ (2*k)*(132*m) := Nat.mul_le_mul_left _ h1
      _ = (264*k)*m := by
        calc
          (2*k)*(132*m) = (2*132)*(k*m) := by ac_rfl
          _ = (264*k)*m := by exact (Nat.mul_assoc 264 k m).symm
      _ ≤ m*m := Nat.mul_le_mul_right _ (by omega)
  have h3 : m*m ≤ 2*(triangle m).length := by
    rw [triangle_length]
    simp only [Nat.mul_add,Nat.add_mul]
    omega
  have hb : k*(24*m+108) ≤ (triangle m).length := by omega
  have hu := finite_triangle_upper c m hs hc
  calc
    9*k*total (triangle m) (fun p => if c p then 1 else 0) =
        k*(9*total (triangle m) (fun p => if c p then 1 else 0)) := by ac_rfl
    _ ≤ k*(4*(triangle m).length+24*m+108) := Nat.mul_le_mul_left _ hu
    _ = 4*k*(triangle m).length+k*(24*m+108) := by
      simp only [Nat.mul_add, Nat.mul_assoc]
      rw [Nat.mul_left_comm k 4]
      omega
    _ ≤ 4*k*(triangle m).length+(triangle m).length := Nat.add_le_add_left hb _

#print axioms finite_triangle_epsilon
end TriangleCertificate
