import GraphDual
open P3Weighted WeightedCycleDual GraphDual
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace CycleWitness

def at3 (a b c i : Nat) : Nat := if i=0 then a else if i=1 then b else c

def nearB (i j : Nat) : Bool := decide (i≤j+1 ∧ j≤i+1)
theorem nearB_iff (i j : Nat) : nearB i j=true ↔ near i j := by simp [nearB,near]

def localCheck (a b c : Nat) : Bool :=
  let pts := ((List.range 3).flatMap fun i =>
    ((List.range 7).filter (at3 a b c i).testBit).map fun x => (i,x))
  pts.all fun y => pts.all fun x => pts.all fun z =>
    !(nearB x.1 y.1 && nearB y.1 z.1 && e7 x.2 y.2 && e7 y.2 z.2) ||
      (nearB x.1 z.1 && e7 x.2 z.2)

theorem localCheck_sound (a b c : Nat) (hc : localCheck a b c=true)
    (i j k x y z : Nat) (hi : i<3) (hj : j<3) (hk : k<3)
    (hx : x<7) (hy : y<7) (hz : z<7)
    (hix : (at3 a b c i).testBit x=true)
    (hjy : (at3 a b c j).testBit y=true)
    (hkz : (at3 a b c k).testBit z=true)
    (hij : near i j) (hjk : near j k) (hxy : e7 x y=true) (hyz : e7 y z=true) :
    near i k ∧ e7 x z=true := by
  let pts := (List.range 3).flatMap fun i =>
    ((List.range 7).filter (at3 a b c i).testBit).map fun x => (i,x)
  have mem (r v : Nat) (hr:r<3) (hv:v<7)
      (hs : (at3 a b c r).testBit v=true) : (r,v) ∈ pts := by
    apply List.mem_flatMap.mpr
    exact ⟨r,List.mem_range.mpr hr,List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨List.mem_range.mpr hv,hs⟩,rfl⟩⟩
  change (pts.all _) = true at hc
  rw [List.all_eq_true] at hc
  have h1 := hc (j,y) (mem j y hj hy hjy)
  rw [List.all_eq_true] at h1
  have h2 := h1 (i,x) (mem i x hi hx hix)
  rw [List.all_eq_true] at h2
  have h3 := h2 (k,z) (mem k z hk hz hkz)
  have h01 := (nearB_iff _ _).mpr hij
  have h12 := (nearB_iff _ _).mpr hjk
  simp [h01,h12,hxy,hyz] at h3
  exact ⟨(nearB_iff _ _).mp h3.1,h3.2⟩

def period (k : Nat) : Nat := 3*k+12

def pre (i : Nat) : Nat := if i%3=0 then 27 else if i%3=1 then 24 else 3

def tail (i : Nat) : Nat := [65,12,108,96,6,48,51,3,24,3][i]?.getD 0

def raw (k i : Nat) : Nat := if i<3*k+2 then pre i else tail (i-(3*k+2))

def row (k i : Nat) : Nat := raw k (i % period k)

def chosen (k i x : Nat) : Bool := (row k i).testBit (x%7)

theorem pre_triples (i : Nat) : localCheck (pre i) (pre (i+1)) (pre (i+2))=true := by
  have C0 : localCheck 27 24 3=true := by decide
  have C1 : localCheck 24 3 27=true := by decide
  have C2 : localCheck 3 27 24=true := by decide
  have m : i%3=0 ∨ i%3=1 ∨ i%3=2 := by omega
  rcases m with m|m|m
  · have m1 : (i+1)%3=1 := by omega
    have m2 : (i+2)%3=2 := by omega
    simpa [pre,m,m1,m2] using C0
  · have m1 : (i+1)%3=2 := by omega
    have m2 : (i+2)%3=0 := by omega
    simpa [pre,m,m1,m2] using C1
  · have m1 : (i+1)%3=0 := by omega
    have m2 : (i+2)%3=1 := by omega
    simpa [pre,m,m1,m2] using C2

theorem row_pre (k i : Nat) (h : i<3*k+2) : row k i=pre i := by
  unfold row raw
  rw [Nat.mod_eq_of_lt (show i<period k by unfold period;omega)]
  simp [h]

theorem row_periodic (k i j : Nat) (h : i%period k=j%period k) :
    row k i=row k j := by simp [row,h]

#print axioms localCheck_sound
#print axioms pre_triples

theorem end0 (k : Nat) : row k (3*k+0)=27 := by
  rw [row_pre k _ (by omega)]
  have hm : (3*k+0)%3=0 := by omega
  simp [pre,hm]

theorem end1 (k : Nat) : row k (3*k+1)=24 := by
  rw [row_pre k _ (by omega)]
  have hm : (3*k+1)%3=1 := by omega
  simp [pre,hm]

theorem end2 (k : Nat) : row k (3*k+2)=65 := by
  unfold row
  rw [Nat.mod_eq_of_lt (show 3*k+2<period k by unfold period;omega)]
  unfold raw
  have h : ¬ 3*k+2<3*k+2 := by omega
  have d : 3*k+2-(3*k+2)=0 := by omega
  simp [h,d,tail]

theorem end3 (k : Nat) : row k (3*k+3)=12 := by
  unfold row
  rw [Nat.mod_eq_of_lt (show 3*k+3<period k by unfold period;omega)]
  unfold raw
  have h : ¬ 3*k+3<3*k+2 := by omega
  have d : 3*k+3-(3*k+2)=1 := by omega
  simp [h,d,tail]

theorem end4 (k : Nat) : row k (3*k+4)=108 := by
  unfold row
  rw [Nat.mod_eq_of_lt (show 3*k+4<period k by unfold period;omega)]
  unfold raw
  have h : ¬ 3*k+4<3*k+2 := by omega
  have d : 3*k+4-(3*k+2)=2 := by omega
  simp [h,d,tail]

theorem end5 (k : Nat) : row k (3*k+5)=96 := by
  unfold row
  rw [Nat.mod_eq_of_lt (show 3*k+5<period k by unfold period;omega)]
  unfold raw
  have h : ¬ 3*k+5<3*k+2 := by omega
  have d : 3*k+5-(3*k+2)=3 := by omega
  simp [h,d,tail]

theorem end6 (k : Nat) : row k (3*k+6)=6 := by
  unfold row
  rw [Nat.mod_eq_of_lt (show 3*k+6<period k by unfold period;omega)]
  unfold raw
  have h : ¬ 3*k+6<3*k+2 := by omega
  have d : 3*k+6-(3*k+2)=4 := by omega
  simp [h,d,tail]

theorem end7 (k : Nat) : row k (3*k+7)=48 := by
  unfold row
  rw [Nat.mod_eq_of_lt (show 3*k+7<period k by unfold period;omega)]
  unfold raw
  have h : ¬ 3*k+7<3*k+2 := by omega
  have d : 3*k+7-(3*k+2)=5 := by omega
  simp [h,d,tail]

theorem end8 (k : Nat) : row k (3*k+8)=51 := by
  unfold row
  rw [Nat.mod_eq_of_lt (show 3*k+8<period k by unfold period;omega)]
  unfold raw
  have h : ¬ 3*k+8<3*k+2 := by omega
  have d : 3*k+8-(3*k+2)=6 := by omega
  simp [h,d,tail]

theorem end9 (k : Nat) : row k (3*k+9)=3 := by
  unfold row
  rw [Nat.mod_eq_of_lt (show 3*k+9<period k by unfold period;omega)]
  unfold raw
  have h : ¬ 3*k+9<3*k+2 := by omega
  have d : 3*k+9-(3*k+2)=7 := by omega
  simp [h,d,tail]

theorem end10 (k : Nat) : row k (3*k+10)=24 := by
  unfold row
  rw [Nat.mod_eq_of_lt (show 3*k+10<period k by unfold period;omega)]
  unfold raw
  have h : ¬ 3*k+10<3*k+2 := by omega
  have d : 3*k+10-(3*k+2)=8 := by omega
  simp [h,d,tail]

theorem end11 (k : Nat) : row k (3*k+11)=3 := by
  unfold row
  rw [Nat.mod_eq_of_lt (show 3*k+11<period k by unfold period;omega)]
  unfold raw
  have h : ¬ 3*k+11<3*k+2 := by omega
  have d : 3*k+11-(3*k+2)=9 := by omega
  simp [h,d,tail]

theorem end12 (k : Nat) : row k (3*k+12)=27 := by
  unfold row
  have h : 3*k+12≥period k := by unfold period;omega
  rw [Nat.mod_eq_sub_mod h]
  have d : 3*k+12-period k=0 := by unfold period;omega
  rw [d,Nat.mod_eq_of_lt (show 0<period k by unfold period;omega)]
  unfold raw
  have h' : 0<3*k+2 := by omega
  simp [h',pre]

theorem end13 (k : Nat) : row k (3*k+13)=24 := by
  unfold row
  have h : 3*k+13≥period k := by unfold period;omega
  rw [Nat.mod_eq_sub_mod h]
  have d : 3*k+13-period k=1 := by unfold period;omega
  rw [d,Nat.mod_eq_of_lt (show 1<period k by unfold period;omega)]
  unfold raw
  have h' : 1<3*k+2 := by omega
  simp [h',pre]

theorem all_triples_low (k i : Nat) (hi : i<period k) :
    localCheck (row k i) (row k (i+1)) (row k (i+2))=true := by
  by_cases hp : i<3*k
  · rw [row_pre k i (by omega),row_pre k (i+1) (by omega),row_pre k (i+2) (by omega)]
    exact pre_triples i
  unfold period at hi
  have hc : i=3*k+0 ∨ i=3*k+1 ∨ i=3*k+2 ∨ i=3*k+3 ∨ i=3*k+4 ∨ i=3*k+5 ∨ i=3*k+6 ∨ i=3*k+7 ∨ i=3*k+8 ∨ i=3*k+9 ∨ i=3*k+10 ∨ i=3*k+11 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change localCheck (row k (3*k+0)) (row k (3*k+1)) (row k (3*k+2))=true
    rw [end0,end1,end2]
    decide
  · change localCheck (row k (3*k+1)) (row k (3*k+2)) (row k (3*k+3))=true
    rw [end1,end2,end3]
    decide
  · change localCheck (row k (3*k+2)) (row k (3*k+3)) (row k (3*k+4))=true
    rw [end2,end3,end4]
    decide
  · change localCheck (row k (3*k+3)) (row k (3*k+4)) (row k (3*k+5))=true
    rw [end3,end4,end5]
    decide
  · change localCheck (row k (3*k+4)) (row k (3*k+5)) (row k (3*k+6))=true
    rw [end4,end5,end6]
    decide
  · change localCheck (row k (3*k+5)) (row k (3*k+6)) (row k (3*k+7))=true
    rw [end5,end6,end7]
    decide
  · change localCheck (row k (3*k+6)) (row k (3*k+7)) (row k (3*k+8))=true
    rw [end6,end7,end8]
    decide
  · change localCheck (row k (3*k+7)) (row k (3*k+8)) (row k (3*k+9))=true
    rw [end7,end8,end9]
    decide
  · change localCheck (row k (3*k+8)) (row k (3*k+9)) (row k (3*k+10))=true
    rw [end8,end9,end10]
    decide
  · change localCheck (row k (3*k+9)) (row k (3*k+10)) (row k (3*k+11))=true
    rw [end9,end10,end11]
    decide
  · change localCheck (row k (3*k+10)) (row k (3*k+11)) (row k (3*k+12))=true
    rw [end10,end11,end12]
    decide
  · change localCheck (row k (3*k+11)) (row k (3*k+12)) (row k (3*k+13))=true
    rw [end11,end12,end13]
    decide

theorem mod_shift (n a d : Nat) : (a+d)%n=((a%n)+d)%n := by
  calc
    (a+d)%n = (a%n+d%n)%n := Nat.add_mod a d n
    _ = ((a%n)+d)%n := by rw [Nat.add_mod (a%n) d n,Nat.mod_mod]

theorem all_triples (k i : Nat) : localCheck (row k i) (row k (i+1)) (row k (i+2))=true := by
  have hn : 0<period k := by unfold period;omega
  have h := all_triples_low k (i%period k) (Nat.mod_lt i hn)
  unfold row at *
  rw [Nat.mod_mod] at h
  rw [mod_shift (period k) i 1,mod_shift (period k) i 2]
  exact h

#print axioms all_triples


theorem succ_mod_inj (n i j : Nat) (hn:0<n)
    (h:(i+1)%n=(j+1)%n) : i%n=j%n := by
  rw [mod_shift n i 1,mod_shift n j 1] at h
  have hi:=Nat.mod_lt i hn
  have hj:=Nat.mod_lt j hn
  by_cases bi : i%n+1<n
  · rw [Nat.mod_eq_of_lt bi] at h
    by_cases bj : j%n+1<n
    · rw [Nat.mod_eq_of_lt bj] at h; omega
    · rw [Nat.mod_eq_sub_mod (by omega : j%n+1≥n)] at h
      rw [Nat.mod_eq_of_lt (by omega : j%n+1-n<n)] at h
      omega
  · rw [Nat.mod_eq_sub_mod (by omega : i%n+1≥n)] at h
    rw [Nat.mod_eq_of_lt (by omega : i%n+1-n<n)] at h
    by_cases bj : j%n+1<n
    · rw [Nat.mod_eq_of_lt bj] at h; omega
    · rw [Nat.mod_eq_sub_mod (by omega : j%n+1≥n)] at h
      rw [Nat.mod_eq_of_lt (by omega : j%n+1-n<n)] at h
      omega

theorem center_mod (n j : Nat) (hn:0<n) : (j+n-1+1)%n=j%n := by
  have h : j+n-1+1=j+n := by omega
  rw [h,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

theorem after_center_mod (n j : Nat) (hn:0<n) : (j+n-1+2)%n=(j+1)%n := by
  have h : j+n-1+2=j+1+n := by omega
  rw [h,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

theorem neighbor_local (n i j : Nat) (hn:0<n) (h:cycleNear n i j) :
    ∃ r, r<3 ∧ i%n=(j+n-1+r)%n := by
  rcases h with h|h|h
  · exact ⟨1,by decide,h.trans (center_mod n j hn).symm⟩
  · refine ⟨0,by decide,?_⟩
    simp only [Nat.add_zero]
    apply succ_mod_inj n i (j+n-1) hn
    exact h.trans (center_mod n j hn).symm
  · exact ⟨2,by decide,h.symm.trans (after_center_mod n j hn).symm⟩

theorem cycleNear_congr (n i j a b : Nat) (hi:i%n=a%n) (hj:j%n=b%n) :
    cycleNear n i j ↔ cycleNear n a b := by
  unfold cycleNear
  have h1 : (i+1)%n=(a+1)%n := by rw [mod_shift n i 1,hi,← mod_shift n a 1]
  have h2 : (j+1)%n=(b+1)%n := by rw [mod_shift n j 1,hj,← mod_shift n b 1]
  rw [hi,hj,h1,h2]

theorem e7_reduce (x y : Nat) : e7 (x%7) (y%7)=e7 x y := by
  unfold e7
  simp only [Nat.mod_mod]
  rw [← mod_shift 7 x 1,← mod_shift 7 y 1]

theorem localRow (k a i : Nat) (hi:i<3) :
    at3 (row k a) (row k (a+1)) (row k (a+2)) i=row k (a+i) := by
  have hc : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hc with rfl|rfl|rfl <;> simp [at3]

theorem witness_cluster (k : Nat) : CyclicProductCluster (period k) e7 (chosen k) := by
  intro i j l x y z hx hy hz hxy hyz hij hjl
  let n:=period k
  have hn : 0<n := by dsimp [n,period];omega
  let a:=j+n-1
  obtain ⟨r,hr,hir⟩ := neighbor_local n i j hn hij
  obtain ⟨t,ht,hlt⟩ := neighbor_local n l j hn (cycle_near_symm n j l hjl)
  have hj1 : j%n=(a+1)%n := (center_mod n j hn).symm
  change i%n=(a+r)%n at hir
  change l%n=(a+t)%n at hlt
  have hx1 : x%7<7 := Nat.mod_lt x (by decide)
  have hy1 : y%7<7 := Nat.mod_lt y (by decide)
  have hz1 : z%7<7 := Nat.mod_lt z (by decide)
  have hx2 : (at3 (row k a) (row k (a+1)) (row k (a+2)) r).testBit (x%7)=true := by
    rw [localRow k a r hr,← row_periodic k i _ hir]
    exact hx
  have hy2 : (at3 (row k a) (row k (a+1)) (row k (a+2)) 1).testBit (y%7)=true := by
    rw [localRow k a 1 (by decide),← row_periodic k j _ hj1]
    exact hy
  have hz2 : (at3 (row k a) (row k (a+1)) (row k (a+2)) t).testBit (z%7)=true := by
    rw [localRow k a t ht,← row_periodic k l _ hlt]
    exact hz
  have hn1 : near r 1 := by unfold near;omega
  have hn2 : near 1 t := by unfold near;omega
  have he1 : e7 (x%7) (y%7)=true := by rw [e7_reduce];exact hxy
  have he2 : e7 (y%7) (z%7)=true := by rw [e7_reduce];exact hyz
  obtain ⟨hr2,he⟩ := localCheck_sound _ _ _ (all_triples k a) r 1 t
    (x%7) (y%7) (z%7) hr (by decide) ht hx1 hy1 hz1 hx2 hy2 hz2 hn1 hn2 he1 he2
  rw [e7_reduce] at he
  exact ⟨he,(cycleNear_congr n i l (a+r) (a+t) hir hlt).mpr (shift_near n a r t hr2)⟩

#print axioms witness_cluster


def count (m : Nat) : Nat := score (fun _=>1) (fun x=>m.testBit (x%7)) (List.range 7)
def counts (k i : Nat) : Nat := count (row k i)

theorem pre_count_triple (i : Nat) : count (pre i)+count (pre (i+1))+count (pre (i+2))=8 := by
  have c0 : count 27=4 := by decide
  have c1 : count 24=2 := by decide
  have c2 : count 3=2 := by decide
  have m : i%3=0 ∨ i%3=1 ∨ i%3=2 := by omega
  rcases m with m|m|m
  · have m1 : (i+1)%3=1 := by omega
    have m2 : (i+2)%3=2 := by omega
    simp [pre,m,m1,m2,c0,c1,c2]
  · have m1 : (i+1)%3=2 := by omega
    have m2 : (i+2)%3=0 := by omega
    simp [pre,m,m1,m2,c0,c1,c2]
  · have m1 : (i+1)%3=0 := by omega
    have m2 : (i+2)%3=1 := by omega
    simp [pre,m,m1,m2,c0,c1,c2]

theorem pre_count_sum (k : Nat) : rsum (fun i=>count (pre i)) (3*k)=8*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : 3*(k+1)=3*k+3 := by omega
    rw [h]
    have hs : rsum (fun i=>count (pre i)) (3*k+3) =
      rsum (fun i=>count (pre i)) (3*k)+count (pre (3*k))+
      count (pre (3*k+1))+count (pre (3*k+2)) := by rfl
    rw [hs,ih]
    have ht:=pre_count_triple (3*k)
    omega

theorem rsum_congr (a b : Nat→Nat) (n : Nat) (h : ∀ i<n,a i=b i) :
    rsum a n=rsum b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn := h n (by omega)
    have hc : ∀ i<n,a i=b i := fun i hi=>h i (by omega)
    simp only [rsum,ih hc,hn]

theorem row_count_sum (k : Nat) : rsum (counts k) (period k)=8*k+30 := by
  have hc : rsum (counts k) (3*k)=8*k := by
    rw [rsum_congr (counts k) (fun i=>count (pre i)) (3*k) (by
      intro i hi
      unfold counts
      rw [row_pre k i (by omega)])]
    exact pre_count_sum k
  have hs : rsum (counts k) (period k) = rsum (counts k) (3*k)+count (row k (3*k+0))+count (row k (3*k+1))+count (row k (3*k+2))+count (row k (3*k+3))+count (row k (3*k+4))+count (row k (3*k+5))+count (row k (3*k+6))+count (row k (3*k+7))+count (row k (3*k+8))+count (row k (3*k+9))+count (row k (3*k+10))+count (row k (3*k+11)) := by rfl
  rw [hs,hc,end0,end1,end2,end3,end4,end5,end6,end7,end8,end9,end10,end11]
  have hv : count 27+count 24+count 65+count 12+count 108+count 96+count 6+count 48+count 51+count 3+count 24+count 3=30 := by decide
  omega

theorem mark0 (k : Nat) : counts k 0=4 := by
  unfold counts
  rw [row_pre k 0 (by omega)]
  decide

theorem witness_value (k : Nat) :
    rsum (counts k) (period k)+counts k 0+counts k (3*k+4)+counts k (3*k+8)=42+8*k := by
  rw [row_count_sum,mark0]
  have h4 : counts k (3*k+4)=4 := by unfold counts;rw [end4];decide
  have h8 : counts k (3*k+8)=4 := by unfold counts;rw [end8];decide
  rw [h4,h8]
  omega

theorem chosen_periodic (k i j : Nat) (h : i%period k=j%period k) :
    chosen k i=chosen k j := by funext x;unfold chosen;rw [row_periodic k i j h]

theorem witness_wrap0 (k : Nat) : chosen k (period k)=chosen k 0 := by
  apply chosen_periodic
  simp
theorem witness_wrap1 (k : Nat) : chosen k (period k+1)=chosen k 1 := by
  apply chosen_periodic
  rw [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod]

def familyScore (k : Nat) (s : Nat→Nat→Bool) : Nat :=
  let a := fun i=>score (fun _=>1) (s i) (List.range 7)
  rsum a (period k)+a 0+a (3*k+4)+a (3*k+8)

theorem family_exact (k : Nat) :
    (∀ s, CyclicProductCluster (period k) e7 s →
      s (period k)=s 0 → s (period k+1)=s 1 → familyScore k s≤42+8*k) ∧
    (∃ s, CyclicProductCluster (period k) e7 s ∧
      s (period k)=s 0 ∧ s (period k+1)=s 1 ∧ familyScore k s=42+8*k) := by
  constructor
  · intro s hc w0 w1
    have eq0 : 3*(k+1)+9=period k := by unfold period;omega
    have eq1 : 3*(k+1)+10=period k+1 := by unfold period;omega
    have eq2 : 3*(k+1)+1=3*k+4 := by omega
    have eq3 : 3*(k+1)+5=3*k+8 := by omega
    have h := cycle7_weighted_family_upper s (k+1)
      (by rw [eq0];exact hc) (by rw [eq0];exact w0) (by rw [eq1];exact w1)
    dsimp at h
    rw [eq0,eq2,eq3] at h
    dsimp [familyScore]
    omega
  · exact ⟨chosen k,witness_cluster k,witness_wrap0 k,witness_wrap1 k,witness_value k⟩

#print axioms family_exact


def p7 (x : Nat) : Bool := (27:Nat).testBit (x%7)

theorem cycle7_attainer : Cluster e7 p7 ∧ score (fun _=>1) p7 (List.range 7)=4 := by
  constructor
  · intro x y z hx hy hz hxy hyz
    have hc : localCheck 27 0 0=true := by decide
    have n00 : near 0 0 := by unfold near;omega
    have hxy1 : e7 (x%7) (y%7)=true := by rw [e7_reduce];exact hxy
    have hyz1 : e7 (y%7) (z%7)=true := by rw [e7_reduce];exact hyz
    have h := localCheck_sound 27 0 0 hc 0 0 0 (x%7) (y%7) (z%7)
      (by decide) (by decide) (by decide) (Nat.mod_lt x (by decide))
      (Nat.mod_lt y (by decide)) (Nat.mod_lt z (by decide)) hx hy hz n00 n00 hxy1 hyz1
    rw [e7_reduce] at h
    exact h.2
  · decide

def pResidue (i : Nat) : Bool := decide (i%3≠2)

theorem residue_bit (i : Nat) : bit (pResidue i)=residue i := by
  by_cases h : i%3=2 <;> simp [pResidue,bit,residue,h]

theorem resid_congr (n i j : Nat) (hd:3∣n) (h:i%n=j%n) :
    pResidue i=pResidue j := by
  have h3 : i%3=j%3 := by
    rw [← Nat.mod_mod_of_dvd i hd,← Nat.mod_mod_of_dvd j hd,h]
  unfold pResidue
  rw [h3]

theorem residue_cluster (n : Nat) (hn:n≥4) (hd:3∣n) : Cluster (eN n) pResidue := by
  intro i j l hi hj hl hij hjl
  let a := j+n-1
  obtain ⟨r,hr,hir⟩ := neighbor_local n i j (by omega) ((eN_iff _ _ _).mp hij)
  obtain ⟨t,ht,hlt⟩ := neighbor_local n l j (by omega)
    (cycle_near_symm n j l ((eN_iff _ _ _).mp hjl))
  have hj1 : j%n=(a+1)%n := (center_mod n j (by omega)).symm
  change i%n=(a+r)%n at hir
  change l%n=(a+t)%n at hlt
  have hnr : pResidue (a+r)=true := (resid_congr n i (a+r) hd hir).symm.trans hi
  have hnj : pResidue (a+1)=true := (resid_congr n j (a+1) hd hj1).symm.trans hj
  have hnt : pResidue (a+t)=true := (resid_congr n l (a+t) hd hlt).symm.trans hl
  have hnear : near r t := by
    by_cases h : near r t
    · exact h
    exfalso
    unfold near at h
    have hc : (r=0 ∧ t=2) ∨ (r=2 ∧ t=0) := by omega
    have hb (b : Nat) (hh : pResidue b=true) : residue b=1 := by rw [← residue_bit,hh];rfl
    have hsum := residue_triple a
    rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have h0:=hb a hnr
      have h1:=hb (a+1) hnj
      have h2:=hb (a+2) hnt
      omega
    · have h0:=hb a hnt
      have h1:=hb (a+1) hnj
      have h2:=hb (a+2) hnr
      omega
  exact (eN_iff _ _ _).mpr ((cycleNear_congr n i l (a+r) (a+t) hir hlt).mpr
    (shift_near n a r t hnear))

def factorScore (k : Nat) (p : Nat→Bool) : Nat :=
  let a := fun i=>bit (p i)
  rsum a (period k)+a 0+a (3*k+4)+a (3*k+8)

theorem factor_exact (k : Nat) :
    (∀ p, Cluster (eN (period k)) p →
      p (period k)=p 0 → p (period k+1)=p 1 → factorScore k p≤10+2*k) ∧
    (∃ p, Cluster (eN (period k)) p ∧
      p (period k)=p 0 ∧ p (period k+1)=p 1 ∧ factorScore k p=10+2*k) := by
  have eq0 : 3*(k+1)+9=period k := by unfold period;omega
  have eq1 : 3*(k+1)+10=period k+1 := by unfold period;omega
  have eq2 : 3*(k+1)+1=3*k+4 := by omega
  have eq3 : 3*(k+1)+5=3*k+8 := by omega
  constructor
  · intro p hc w0 w1
    have h := cycle_weighted_factor_upper p (k+1)
      (by rw [eq0];exact hc) (by rw [eq0];exact w0) (by rw [eq1];exact w1)
    dsimp at h
    rw [eq0,eq2,eq3] at h
    dsimp [factorScore]
    omega
  · have hd : 3∣period k := ⟨k+4,by unfold period;omega⟩
    refine ⟨pResidue,residue_cluster _ (by unfold period;omega) hd,?_,?_,?_⟩
    · apply resid_congr _ _ _ hd; simp
    · apply resid_congr _ _ _ hd; rw [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod]
    · have h := (general_factor_attained (k+1)).1
      rw [eq0,eq2,eq3] at h
      dsimp [factorScore]
      have ef : (fun i=>bit (pResidue i))=residue := funext residue_bit
      rw [ef]
      simp only [residue_bit]
      omega

#print axioms cycle7_attainer
#print axioms factor_exact


-- Finite-vertex interpretation (no infinite-domain approximation).
def finAt (n : Nat) (hn : 0<n) (i : Nat) : Fin n := ⟨i%n,Nat.mod_lt i hn⟩

def Lift (n : Nat) (hn:0<n) (s : Fin n→Fin 7→Bool) (i x : Nat) : Bool :=
  s (finAt n hn i) (finAt 7 (by decide) x)

def FiniteCluster (n : Nat) (s : Fin n→Fin 7→Bool) : Prop :=
  ∀ i j l x y z, s i x=true → s j y=true → s l z=true →
    e7 x.val y.val=true → e7 y.val z.val=true →
    cycleNear n i.val j.val → cycleNear n j.val l.val →
    e7 x.val z.val=true ∧ cycleNear n i.val l.val

theorem lift_cluster (n : Nat) (hn:0<n) (s : Fin n→Fin 7→Bool)
    (hc : FiniteCluster n s) : CyclicProductCluster n e7 (Lift n hn s) := by
  intro i j l x y z hx hy hz hxy hyz hij hjl
  have ci (r : Nat) : r%n=(finAt n hn r).val%n := by simp [finAt,Nat.mod_mod]
  have hxy1 : e7 (finAt 7 (by decide) x).val (finAt 7 (by decide) y).val=true := by
    change e7 (x%7) (y%7)=true;rw [e7_reduce];exact hxy
  have hyz1 : e7 (finAt 7 (by decide) y).val (finAt 7 (by decide) z).val=true := by
    change e7 (y%7) (z%7)=true;rw [e7_reduce];exact hyz
  have h1 := (cycleNear_congr n i j _ _ (ci i) (ci j)).mp hij
  have h2 := (cycleNear_congr n j l _ _ (ci j) (ci l)).mp hjl
  obtain ⟨he,hr⟩ := hc _ _ _ _ _ _ hx hy hz hxy1 hyz1 h1 h2
  change e7 (x%7) (z%7)=true at he
  rw [e7_reduce] at he
  exact ⟨he,(cycleNear_congr n i l _ _ (ci i) (ci l)).mpr hr⟩

theorem lift_wrap0 (n : Nat) (hn:0<n) (s : Fin n→Fin 7→Bool) :
    Lift n hn s n=Lift n hn s 0 := by
  have e : finAt n hn n=finAt n hn 0 := by apply Fin.ext; simp [finAt]
  funext x
  unfold Lift
  rw [e]
theorem lift_wrap1 (n : Nat) (hn:0<n) (s : Fin n→Fin 7→Bool) :
    Lift n hn s (n+1)=Lift n hn s 1 := by
  have e : finAt n hn (n+1)=finAt n hn 1 := by
    apply Fin.ext; simp only [finAt]
    rw [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod]
  funext x
  unfold Lift
  rw [e]

def finiteWitness (k : Nat) (i : Fin (period k)) (x : Fin 7) : Bool :=
  chosen k i.val x.val

theorem finite_witness_cluster (k : Nat) : FiniteCluster (period k) (finiteWitness k) := by
  intro i j l x y z hx hy hz hxy hyz hij hjl
  exact witness_cluster k i.val j.val l.val x.val y.val z.val hx hy hz hxy hyz hij hjl

theorem lift_witness (k : Nat) (h : 0<period k) :
    Lift (period k) h (finiteWitness k)=chosen k := by
  funext i x
  unfold Lift finiteWitness
  change chosen k (i%period k) (x%7)=chosen k i x
  unfold chosen
  rw [row_periodic k (i%period k) i (Nat.mod_mod _ _),Nat.mod_mod]

def finiteFamilyScore (k : Nat) (s : Fin (period k)→Fin 7→Bool) : Nat :=
  familyScore k (Lift (period k) (by unfold period;omega) s)

theorem finite_family_exact (k : Nat) :
    (∀ s, FiniteCluster (period k) s → finiteFamilyScore k s≤42+8*k) ∧
    (∃ s, FiniteCluster (period k) s ∧ finiteFamilyScore k s=42+8*k) := by
  have hn : 0<period k := by unfold period;omega
  constructor
  · intro s h
    exact (family_exact k).1 (Lift (period k) hn s) (lift_cluster _ hn s h)
      (lift_wrap0 _ hn s) (lift_wrap1 _ hn s)
  · refine ⟨finiteWitness k,finite_witness_cluster k,?_⟩
    unfold finiteFamilyScore
    rw [lift_witness k hn]
    exact witness_value k

#print axioms finite_family_exact


def LiftFactor (n : Nat) (hn : 0<n) (p : Fin n→Bool) (i:Nat) : Bool :=
  p (finAt n hn i)

def FiniteFactorCluster (n : Nat) (p : Fin n→Bool) : Prop :=
  ∀ i j l, p i=true → p j=true → p l=true →
    eN n i.val j.val=true → eN n j.val l.val=true → eN n i.val l.val=true

theorem lift_factor_cluster (n : Nat) (hn:0<n) (p : Fin n→Bool)
    (hc : FiniteFactorCluster n p) : Cluster (eN n) (LiftFactor n hn p) := by
  intro i j l hi hj hl hij hjl
  have ci (r : Nat) : r%n=(finAt n hn r).val%n := by simp [finAt,Nat.mod_mod]
  have h1 := (cycleNear_congr n i j _ _ (ci i) (ci j)).mp ((eN_iff _ _ _).mp hij)
  have h2 := (cycleNear_congr n j l _ _ (ci j) (ci l)).mp ((eN_iff _ _ _).mp hjl)
  have h := hc _ _ _ hi hj hl ((eN_iff _ _ _).mpr h1) ((eN_iff _ _ _).mpr h2)
  exact (eN_iff _ _ _).mpr ((cycleNear_congr n i l _ _ (ci i) (ci l)).mpr ((eN_iff _ _ _).mp h))

theorem lift_factor_wrap0 (n : Nat) (hn:0<n) (p : Fin n→Bool) :
    LiftFactor n hn p n=LiftFactor n hn p 0 := by
  have e : finAt n hn n=finAt n hn 0 := by apply Fin.ext; simp [finAt]
  unfold LiftFactor;rw [e]
theorem lift_factor_wrap1 (n : Nat) (hn:0<n) (p : Fin n→Bool) :
    LiftFactor n hn p (n+1)=LiftFactor n hn p 1 := by
  have e : finAt n hn (n+1)=finAt n hn 1 := by
    apply Fin.ext;simp only [finAt]
    rw [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod]
  unfold LiftFactor;rw [e]

def finiteFactorScore (k : Nat) (p : Fin (period k)→Bool) : Nat :=
  factorScore k (LiftFactor (period k) (by unfold period;omega) p)

theorem finite_factor_exact (k : Nat) :
    (∀ p, FiniteFactorCluster (period k) p → finiteFactorScore k p≤10+2*k) ∧
    (∃ p, FiniteFactorCluster (period k) p ∧ finiteFactorScore k p=10+2*k) := by
  have hn : 0<period k := by unfold period;omega
  have hd : 3∣period k := ⟨k+4,by unfold period;omega⟩
  constructor
  · intro p h
    exact (factor_exact k).1 (LiftFactor (period k) hn p) (lift_factor_cluster _ hn p h)
      (lift_factor_wrap0 _ hn p) (lift_factor_wrap1 _ hn p)
  · let p : Fin (period k)→Bool := fun i=>pResidue i.val
    refine ⟨p,?_,?_⟩
    · intro i j l hi hj hl hij hjl
      exact residue_cluster _ (by unfold period;omega) hd _ _ _ hi hj hl hij hjl
    · have e : LiftFactor (period k) hn p=pResidue := by
        funext i
        exact resid_congr (period k) (i%period k) i hd (Nat.mod_mod _ _)
      unfold finiteFactorScore
      rw [e]
      have h := (general_factor_attained (k+1)).1
      have eq0 : 3*(k+1)+9=period k := by unfold period;omega
      have eq2 : 3*(k+1)+1=3*k+4 := by omega
      have eq3 : 3*(k+1)+5=3*k+8 := by omega
      rw [eq0,eq2,eq3] at h
      dsimp [factorScore]
      rw [funext residue_bit]
      simp only [residue_bit]
      omega

def finite7Score (p : Fin 7→Bool) : Nat :=
  score (fun _=>1) (LiftFactor 7 (by decide) p) (List.range 7)

theorem finite7_exact :
    (∀ p, FiniteFactorCluster 7 p → finite7Score p≤4) ∧
    (∃ p, FiniteFactorCluster 7 p ∧ finite7Score p=4) := by
  constructor
  · intro p hc
    exact cycle7_cap _ (lift_factor_cluster 7 (by decide) p hc)
  · let p : Fin 7→Bool := fun i=>p7 i.val
    refine ⟨p,?_,?_⟩
    · intro i j l hi hj hl hij hjl
      exact cycle7_attainer.1 _ _ _ hi hj hl hij hjl
    · have e : LiftFactor 7 (by decide) p=p7 := by
        funext i
        change (27:Nat).testBit (i%7%7)=(27:Nat).testBit (i%7)
        rw [Nat.mod_mod]
      unfold finite7Score
      rw [e]
      exact cycle7_attainer.2

theorem finite_family_counterexample (k : Nat) :
    (∀ p, FiniteFactorCluster 7 p → finite7Score p≤4) ∧
    (∃ p, FiniteFactorCluster 7 p ∧ finite7Score p=4) ∧
    (∀ p, FiniteFactorCluster (period k) p → finiteFactorScore k p≤10+2*k) ∧
    (∃ p, FiniteFactorCluster (period k) p ∧ finiteFactorScore k p=10+2*k) ∧
    (∀ s, FiniteCluster (period k) s → finiteFamilyScore k s≤42+8*k) ∧
    (∃ s, FiniteCluster (period k) s ∧ finiteFamilyScore k s=42+8*k) ∧
    4*(10+2*k)<42+8*k := by
  exact ⟨finite7_exact.1,finite7_exact.2,(finite_factor_exact k).1,
    (finite_factor_exact k).2,(finite_family_exact k).1,(finite_family_exact k).2,by omega⟩

#print axioms finite_family_counterexample

end CycleWitness
