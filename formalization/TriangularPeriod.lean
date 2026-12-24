import TriangularUpper
import TriangularLower

namespace TriangleCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The six possible triangular faces through a retained origin.  The roles
are the left and right endpoints of the horizontal edge and its third vertex,
with upward and downward triangles distinguished. -/
def starMask (c : Point → Bool) : BitVec 7 := BitVec.ofBoolListLE [c ((0 : Int), (0 : Int)), c ((1 : Int), (0 : Int)), c ((0 : Int), (1 : Int)), c ((-1 : Int), (1 : Int)), c ((-1 : Int), (0 : Int)), c ((0 : Int), (-1 : Int)), c ((1 : Int), (-1 : Int))]

def selected (p : BitVec 7) : Nat := if p.getLsbD 0 then 1 else 0

def starOK (p : BitVec 7) : Bool :=
  (!(p.getLsbD 0 && p.getLsbD 1 && p.getLsbD 3)) &&
  (!(p.getLsbD 0 && p.getLsbD 1 && p.getLsbD 4)) &&
  (!(p.getLsbD 0 && p.getLsbD 1 && p.getLsbD 5)) &&
  (!(p.getLsbD 0 && p.getLsbD 2 && p.getLsbD 4)) &&
  (!(p.getLsbD 0 && p.getLsbD 2 && p.getLsbD 5)) &&
  (!(p.getLsbD 0 && p.getLsbD 2 && p.getLsbD 6)) &&
  (!(p.getLsbD 0 && p.getLsbD 3 && p.getLsbD 5)) &&
  (!(p.getLsbD 0 && p.getLsbD 3 && p.getLsbD 6)) &&
  (!(p.getLsbD 0 && p.getLsbD 4 && p.getLsbD 6))

def lu (p : BitVec 7) : Nat := if p.getLsbD 0 && p.getLsbD 1 && p.getLsbD 2 then 1 else 0
def ru (p : BitVec 7) : Nat := if p.getLsbD 0 && p.getLsbD 3 && p.getLsbD 4 then 1 else 0
def au (p : BitVec 7) : Nat := if p.getLsbD 0 && p.getLsbD 5 && p.getLsbD 6 then 1 else 0
def ld (p : BitVec 7) : Nat := if p.getLsbD 0 && p.getLsbD 1 && p.getLsbD 6 then 1 else 0
def rd (p : BitVec 7) : Nat := if p.getLsbD 0 && p.getLsbD 4 && p.getLsbD 5 then 1 else 0
def ad (p : BitVec 7) : Nat := if p.getLsbD 0 && p.getLsbD 2 && p.getLsbD 3 then 1 else 0
def roleSum (p : BitVec 7) : Nat := lu p + ru p + au p + ld p + rd p + ad p

theorem star_table : ∀ p : BitVec 7, starOK p = true →
    roleSum p ≤ selected p ∧ 56 * selected p ≤ (demand p).toNat + 2 * roleSum p := by
  decide

theorem star_ok (c : Point → Bool) (h : clusterColor c) : starOK (starMask c) = true := by
  have H0 := h ((1 : Int), (0 : Int)) ((0 : Int), (0 : Int)) ((-1 : Int), (1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C0 : (!(c ((0 : Int), (0 : Int)) && c ((1 : Int), (0 : Int)) && c ((-1 : Int), (1 : Int)))) = true := by
    simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H0
  have H1 := h ((1 : Int), (0 : Int)) ((0 : Int), (0 : Int)) ((-1 : Int), (0 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C1 : (!(c ((0 : Int), (0 : Int)) && c ((1 : Int), (0 : Int)) && c ((-1 : Int), (0 : Int)))) = true := by
    simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H1
  have H2 := h ((1 : Int), (0 : Int)) ((0 : Int), (0 : Int)) ((0 : Int), (-1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C2 : (!(c ((0 : Int), (0 : Int)) && c ((1 : Int), (0 : Int)) && c ((0 : Int), (-1 : Int)))) = true := by
    simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H2
  have H3 := h ((0 : Int), (1 : Int)) ((0 : Int), (0 : Int)) ((-1 : Int), (0 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C3 : (!(c ((0 : Int), (0 : Int)) && c ((0 : Int), (1 : Int)) && c ((-1 : Int), (0 : Int)))) = true := by
    simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H3
  have H4 := h ((0 : Int), (1 : Int)) ((0 : Int), (0 : Int)) ((0 : Int), (-1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C4 : (!(c ((0 : Int), (0 : Int)) && c ((0 : Int), (1 : Int)) && c ((0 : Int), (-1 : Int)))) = true := by
    simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H4
  have H5 := h ((0 : Int), (1 : Int)) ((0 : Int), (0 : Int)) ((1 : Int), (-1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C5 : (!(c ((0 : Int), (0 : Int)) && c ((0 : Int), (1 : Int)) && c ((1 : Int), (-1 : Int)))) = true := by
    simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H5
  have H6 := h ((-1 : Int), (1 : Int)) ((0 : Int), (0 : Int)) ((0 : Int), (-1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C6 : (!(c ((0 : Int), (0 : Int)) && c ((-1 : Int), (1 : Int)) && c ((0 : Int), (-1 : Int)))) = true := by
    simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H6
  have H7 := h ((-1 : Int), (1 : Int)) ((0 : Int), (0 : Int)) ((1 : Int), (-1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C7 : (!(c ((0 : Int), (0 : Int)) && c ((-1 : Int), (1 : Int)) && c ((1 : Int), (-1 : Int)))) = true := by
    simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H7
  have H8 := h ((-1 : Int), (0 : Int)) ((0 : Int), (0 : Int)) ((1 : Int), (-1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C8 : (!(c ((0 : Int), (0 : Int)) && c ((-1 : Int), (0 : Int)) && c ((1 : Int), (-1 : Int)))) = true := by
    simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H8
  simp only [starOK, starMask, BitVec.getLsb_ofBoolListLE, List.getD_cons_zero, List.getD_cons_succ, C0, C1, C2, C3, C4, C5, C6, C7, C8, Bool.true_and]

private theorem pack_eq (b0 b1 b2 b3 b4 b5 b6 : Bool) :
    (BitVec.ofBoolListLE [b0,b1,b2,b3,b4,b5,b6]) =
    (if b0 then (1 : BitVec 7) else 0) + (if b1 then (2 : BitVec 7) else 0) + (if b2 then (4 : BitVec 7) else 0) + (if b3 then (8 : BitVec 7) else 0) + (if b4 then (16 : BitVec 7) else 0) + (if b5 then (32 : BitVec 7) else 0) + (if b6 then (64 : BitVec 7) else 0) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> rfl
theorem demand_star (c : Point → Bool) : demand (starMask c) = centerDemand (mask c) := by
  simp only [centerDemand, starMask, mask, BitVec.getLsb_ofBoolListLE, List.getD_cons_zero, List.getD_cons_succ]
  rw [pack_eq]

theorem selected_star (c : Point → Bool) : selected (starMask c) = (if c ((0 : Int), (0 : Int)) then 1 else 0) := by
  simp only [selected, starMask, BitVec.getLsb_ofBoolListLE, List.getD_cons_zero]
theorem shift_lu_ru (c : Point → Bool) : lu (starMask c) = ru (starMask (shift c ((1 : Int), (0 : Int)))) := by
  simp only [lu, ru, starMask, BitVec.getLsb_ofBoolListLE, List.getD_cons_zero, List.getD_cons_succ, shift]
  simp [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
theorem shift_lu_au (c : Point → Bool) : lu (starMask c) = au (starMask (shift c ((0 : Int), (1 : Int)))) := by
  simp only [lu, au, starMask, BitVec.getLsb_ofBoolListLE, List.getD_cons_zero, List.getD_cons_succ, shift]
  simp [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
theorem shift_ld_rd (c : Point → Bool) : ld (starMask c) = rd (starMask (shift c ((1 : Int), (0 : Int)))) := by
  simp only [ld, rd, starMask, BitVec.getLsb_ofBoolListLE, List.getD_cons_zero, List.getD_cons_succ, shift]
  simp [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
theorem shift_ld_ad (c : Point → Bool) : ld (starMask c) = ad (starMask (shift c ((1 : Int), (-1 : Int)))) := by
  simp only [ld, ad, starMask, BitVec.getLsb_ofBoolListLE, List.getD_cons_zero, List.getD_cons_succ, shift]
  simp [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
/-- At density 4/9 the period index is divisible by 27.  The model is
the same finite quotient with integer-lattice lifted coloring as in
periodic_upper; it need not have a rectangular fundamental domain. -/
theorem periodic_index_multiple_27 {α : Type} (xs : List α) (atSite : α → Point → Bool)
    (moves : Fin 6 → α → α)
    (hc : ∀ a, clusterColor (atSite a))
    (hm : ∀ k, (xs.map (moves k)).Perm xs)
    (hs0 : ∀ a, atSite (moves 0 a) = shift (atSite a) ((1 : Int), (0 : Int)))
    (hs1 : ∀ a, atSite (moves 1 a) = shift (atSite a) ((0 : Int), (1 : Int)))
    (hs2 : ∀ a, atSite (moves 2 a) = shift (atSite a) ((-1 : Int), (1 : Int)))
    (hs3 : ∀ a, atSite (moves 3 a) = shift (atSite a) ((-1 : Int), (0 : Int)))
    (hs4 : ∀ a, atSite (moves 4 a) = shift (atSite a) ((0 : Int), (-1 : Int)))
    (hs5 : ∀ a, atSite (moves 5 a) = shift (atSite a) ((1 : Int), (-1 : Int)))
    (heq : 9 * total xs (fun a => if atSite a ((0 : Int), (0 : Int)) then 1 else 0) = 4 * xs.length) :
    xs.length % 27 = 0 := by
  have Hupper := periodic_upper xs atSite moves hc hm hs0 hs1 hs2 hs3 hs4 hs5
  have Hrole := total_mono xs (fun a => roleSum (starMask (atSite a))) (fun a => selected (starMask (atSite a))) (fun a _ => (star_table _ (star_ok _ (hc a))).1)
  have Hpenalty := total_mono xs (fun a => 56 * selected (starMask (atSite a))) (fun a => (demand (starMask (atSite a))).toNat + 2 * roleSum (starMask (atSite a))) (fun a _ => (star_table _ (star_ok _ (hc a))).2)
  simp only [total_mul, total_add, demand_star, selected_star] at Hpenalty
  simp only [selected_star] at Hrole
  have Hsame : total xs (fun a => roleSum (starMask (atSite a))) = total xs (fun a => if atSite a ((0 : Int), (0 : Int)) then 1 else 0) := by omega
  have Eluru : total xs (fun a => lu (starMask (atSite a))) = total xs (fun a => ru (starMask (atSite a))) := by
    simp only [shift_lu_ru, ← hs0]
    exact total_move xs (moves 0) (fun a => ru (starMask (atSite a))) (hm 0)
  have Eluau : total xs (fun a => lu (starMask (atSite a))) = total xs (fun a => au (starMask (atSite a))) := by
    simp only [shift_lu_au, ← hs1]
    exact total_move xs (moves 1) (fun a => au (starMask (atSite a))) (hm 1)
  have Eldrd : total xs (fun a => ld (starMask (atSite a))) = total xs (fun a => rd (starMask (atSite a))) := by
    simp only [shift_ld_rd, ← hs0]
    exact total_move xs (moves 0) (fun a => rd (starMask (atSite a))) (hm 0)
  have Eldad : total xs (fun a => ld (starMask (atSite a))) = total xs (fun a => ad (starMask (atSite a))) := by
    simp only [shift_ld_ad, ← hs5]
    exact total_move xs (moves 5) (fun a => ad (starMask (atSite a))) (hm 5)
  simp only [roleSum, total_add] at Hsame
  omega

theorem total_eq_at {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ a ∈ xs, f a ≤ g a) (he : total xs f = total xs g) :
    ∀ a ∈ xs, f a = g a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := total_mono xs f g (fun a ha => h a (by simp [ha]))
    have he' : f x + total xs f = g x + total xs g := by simpa [total] using he
    have hxe : f x = g x := by omega
    have hte : total xs f = total xs g := by omega
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hxe
    · exact ih (fun a ha => h a (by simp [ha])) hte a ha

/-- Every retained vertex at density 4/9 belongs to exactly one
elementary triangular face. An unretained vertex has no such face. -/
theorem periodic_equality_triangle_roles {α : Type} (xs : List α) (atSite : α → Point → Bool)
    (moves : Fin 6 → α → α)
    (hc : ∀ a, clusterColor (atSite a))
    (hm : ∀ k, (xs.map (moves k)).Perm xs)
    (hs0 : ∀ a, atSite (moves 0 a) = shift (atSite a) ((1 : Int), (0 : Int)))
    (hs1 : ∀ a, atSite (moves 1 a) = shift (atSite a) ((0 : Int), (1 : Int)))
    (hs2 : ∀ a, atSite (moves 2 a) = shift (atSite a) ((-1 : Int), (1 : Int)))
    (hs3 : ∀ a, atSite (moves 3 a) = shift (atSite a) ((-1 : Int), (0 : Int)))
    (hs4 : ∀ a, atSite (moves 4 a) = shift (atSite a) ((0 : Int), (-1 : Int)))
    (hs5 : ∀ a, atSite (moves 5 a) = shift (atSite a) ((1 : Int), (-1 : Int)))
    (heq : 9 * total xs (fun a => if atSite a ((0 : Int), (0 : Int)) then 1 else 0) = 4 * xs.length) :
    ∀ a ∈ xs, roleSum (starMask (atSite a)) = (if atSite a ((0 : Int), (0 : Int)) then 1 else 0) := by
  have Hupper := periodic_upper xs atSite moves hc hm hs0 hs1 hs2 hs3 hs4 hs5
  have Hrole := total_mono xs (fun a => roleSum (starMask (atSite a))) (fun a => selected (starMask (atSite a))) (fun a _ => (star_table _ (star_ok _ (hc a))).1)
  have Hpenalty := total_mono xs (fun a => 56 * selected (starMask (atSite a))) (fun a => (demand (starMask (atSite a))).toNat + 2 * roleSum (starMask (atSite a))) (fun a _ => (star_table _ (star_ok _ (hc a))).2)
  simp only [total_mul, total_add, demand_star, selected_star] at Hpenalty
  simp only [selected_star] at Hrole
  have Hsame : total xs (fun a => roleSum (starMask (atSite a))) = total xs (fun a => if atSite a ((0 : Int), (0 : Int)) then 1 else 0) := by omega
  exact total_eq_at xs _ _ (fun a _ => by
    simpa only [selected_star] using (star_table _ (star_ok _ (hc a))).1) Hsame

#print axioms star_table
#print axioms periodic_index_multiple_27
#print axioms periodic_equality_triangle_roles
end TriangleCertificate

namespace TriangleCertificate

/-- The residue coordinates from the 12-of-27 construction yield a witness in
the same abstract quotient representation used for the upper bound. -/
def certificateDir (k : Fin 6) : Point :=
  ([(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)] : List Point).get
    (Fin.cast (by decide : 6 = ([(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)] : List Point).length) k)

def certificateMove (k : Fin 6) (r : Triangular.Residue) : Triangular.Residue :=
  Triangular.advance r (certificateDir k)

theorem witness_moves : ∀ k : Fin 6,
    (Triangular.residues.map (certificateMove k)).Perm Triangular.residues := by decide

theorem residue_lift : ∀ r : Triangular.Residue, Triangular.residue (Triangular.lift r) = r := by
  have h : ∀ a : Fin 9, ∀ b : Fin 3, Triangular.residue (Triangular.lift (a,b)) = (a,b) := by decide
  intro ⟨a,b⟩
  exact h a b

theorem plus_comm (a b : Point) : Triangular.plus a b = Triangular.plus b a := by
  rcases a with ⟨ax,ay⟩; rcases b with ⟨bx,byy⟩
  apply Prod.ext <;> simp [Triangular.plus, Int.add_comm]

theorem residue_translate (p a b : Point) (h : Triangular.residue a = Triangular.residue b) :
    Triangular.residue (Triangular.plus p a) = Triangular.residue (Triangular.plus p b) := by
  rw [plus_comm p a, plus_comm p b, Triangular.residue_plus, Triangular.residue_plus, h]

theorem witness_shift (r : Triangular.Residue) (d : Point) :
    Triangular.translated (Triangular.advance r d) = shift (Triangular.translated r) d := by
  funext p
  change Triangular.chosen (Triangular.residue (Triangular.plus p (Triangular.lift (Triangular.advance r d)))) =
    Triangular.chosen (Triangular.residue (Triangular.plus (Triangular.plus p d) (Triangular.lift r)))
  rw [Triangular.plus_assoc, plus_comm d (Triangular.lift r)]
  congr 1
  apply residue_translate
  rw [residue_lift, Triangular.residue_plus, residue_lift]

theorem near_steps (p q : Point) :
    near p q = true ↔ Triangular.diff q p ∈ Triangular.steps := by
  rcases p with ⟨x,y⟩; rcases q with ⟨u,v⟩
  simp [near, Triangular.diff, Triangular.steps, Bool.or_eq_true, Bool.and_eq_true]
  omega

theorem near_adjacent (p q : Point) : near p q = true ↔ Triangular.adjacent p q := by
  rw [near_steps]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Triangular.step_of_mem h
    exact ⟨i, by rw [hi, Triangular.plus_diff]⟩
  · intro h
    obtain ⟨i,hi⟩ := h
    have he : Triangular.diff q p = Triangular.step i := by
      rw [hi]
      rcases p with ⟨x,y⟩
      rcases hs : Triangular.step i with ⟨u,v⟩
      apply Prod.ext <;> simp [Triangular.diff, Triangular.plus] <;> omega
    rw [he]
    exact List.get_mem _ _

theorem witness_cluster (r : Triangular.Residue) : clusterColor (Triangular.translated r) := by
  intro a b c hab hbc hac hneq
  cases ha : Triangular.translated r a <;> cases hb : Triangular.translated r b <;> cases hc : Triangular.translated r c <;> simp [ha,hb,hc]
  have H := Triangular.translated_cluster r a b c ha hb hc (Or.inr ((near_adjacent a b).mp hab)) (Or.inr ((near_adjacent b c).mp hbc))
  rcases H with he | hed
  · exact hneq he
  · have hh := (near_adjacent a c).mpr hed
    simp [hac] at hh

theorem witness_size : Triangular.residues.length = 27 := by decide
theorem witness_selected : total Triangular.residues (fun a => if Triangular.translated a ((0 : Int), (0 : Int)) then 1 else 0) = 12 := by decide

/-- A genuine 27-site quotient with a lifted cluster coloring, permutation
translations, and density exactly 4/9. -/
theorem witness_periodic_27 :
    Triangular.residues.length = 27 ∧
    (∀ r, clusterColor (Triangular.translated r)) ∧
    (∀ k : Fin 6, (Triangular.residues.map (certificateMove k)).Perm Triangular.residues) ∧
    (∀ r k, Triangular.translated (certificateMove k r) = shift (Triangular.translated r) (certificateDir k)) ∧
    9 * total Triangular.residues (fun a => if Triangular.translated a ((0 : Int), (0 : Int)) then 1 else 0) = 4 * Triangular.residues.length := by
  exact ⟨witness_size, witness_cluster, witness_moves, fun r k => witness_shift r (certificateDir k), by rw [witness_selected,witness_size]⟩

#print axioms witness_periodic_27
end TriangleCertificate
