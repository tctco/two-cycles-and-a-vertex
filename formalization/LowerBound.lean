import Std

namespace Universal

variable {V : Type}

/-- The list is in deletion order: a vertex has at most d neighbors later
    in the list. For a simple graph, d-degeneracy is equivalent to existence
    of such an ordering. -/
def ordered (A : V → V → Bool) (d : Nat) : List V → Prop
  | [] => True
  | a :: as => ((as.filter (A a)).length ≤ d) ∧ ordered A d as

inductive Split : List V → List V → List V → Prop
  | nil : Split [] [] []
  | left (a : V) {vs is fs : List V} : Split vs is fs →
      Split (a :: vs) (a :: is) fs
  | right (a : V) {vs is fs : List V} : Split vs is fs →
      Split (a :: vs) is (a :: fs)

theorem split_count (p : V → Bool) {vs is fs : List V}
    (s : Split vs is fs) :
    (is.filter p).length + (fs.filter p).length = (vs.filter p).length := by
  induction s with
  | nil => rfl
  | left a h ih =>
      cases hp : p a <;> simp [List.filter_cons, hp] at * <;> omega
  | right a h ih =>
      cases hp : p a <;> simp [List.filter_cons, hp] at * <;> omega

theorem split_length {vs is fs : List V} (h : Split vs is fs) :
    is.length + fs.length = vs.length := by
  induction h <;> simp_all <;> omega

theorem split_sublist {vs is fs : List V} (h : Split vs is fs) :
    is.Sublist vs ∧ fs.Sublist vs := by
  induction h with
  | nil => exact ⟨List.Sublist.slnil, List.Sublist.slnil⟩
  | left a h ih => exact ⟨ih.1.cons₂ a, ih.2.cons a⟩
  | right a h ih => exact ⟨ih.1.cons a, ih.2.cons₂ a⟩

/-- The greedy independent/one-degenerate partition, for every ordered
    two-degenerate graph (no finite bound or computation assumed). -/
theorem ordered_partition (A : V → V → Bool) (vs : List V)
    (h : ordered A 2 vs) :
    ∃ is fs, Split vs is fs ∧ ordered A 0 is ∧ ordered A 1 fs := by
  induction vs with
  | nil => exact ⟨[], [], Split.nil, trivial, trivial⟩
  | cons a as ih =>
      have ha : ((as.filter (A a)).length ≤ 2) ∧ ordered A 2 as := h
      obtain ⟨is, fs, sp, hi, hf⟩ := ih ha.2
      have count := split_count (A a) sp
      by_cases hzero : (is.filter (A a)).length = 0
      · exact ⟨a :: is, fs, Split.left a sp, ⟨by omega, hi⟩, hf⟩
      · exact ⟨is, a :: fs, Split.right a sp, hi, ⟨by omega, hf⟩⟩

/-- Deleting vertices cannot raise the count of later neighbors. -/
theorem ordered_sublist (A : V → V → Bool) (d : Nat)
    {xs ys : List V} (s : xs.Sublist ys) (h : ordered A d ys) :
    ordered A d xs := by
  induction s with
  | slnil => trivial
  | cons a s ih =>
      exact ih h.2
  | cons₂ a s ih =>
      have hf := (s.filter (A a)).length_le
      exact ⟨by have hy := h.1; omega, ih h.2⟩

#print axioms ordered_partition
#print axioms ordered_sublist
end Universal

namespace Universal
variable {V : Type}

def symmetric (A : V → V → Bool) : Prop := ∀ a b, A a b = A b a
def loopless (A : V → V → Bool) : Prop := ∀ a, A a a = false

def independent (A : V → V → Bool) (xs : List V) : Prop :=
  xs.Pairwise (fun a b => A a b = false)

def linked (A : V → V → Bool) (a b : V) : Prop := a = b ∨ A a b = true

def cluster (A : V → V → Bool) (xs : List V) : Prop :=
  ∀ a b c, a ∈ xs → b ∈ xs → c ∈ xs →
  linked A a b → linked A b c → linked A a c

theorem ordered_zero_independent (A : V → V → Bool) (xs : List V)
    (h : ordered A 0 xs) : independent A xs := by
  induction xs with
  | nil => simp [independent]
  | cons a as ih =>
      have ha : ((as.filter (A a)).length ≤ 0) ∧ ordered A 0 as := h
      have hnil := List.length_eq_zero_iff.mp (by omega : (as.filter (A a)).length = 0)
      refine List.pairwise_cons.mpr ⟨?_, ih ha.2⟩
      intro b hb
      have hn := List.filter_eq_nil_iff.mp hnil b hb
      cases he : A a b
      · rfl
      · contradiction

theorem independent_no_edge (A : V → V → Bool) (hs : symmetric A) (hl : loopless A)
    (xs : List V) (h : independent A xs) {u v : V} (hu : u ∈ xs) (hv : v ∈ xs) :
    A u v = false := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
      have ha := List.pairwise_cons.mp h
      rcases List.mem_cons.mp hu with hu | hu <;> rcases List.mem_cons.mp hv with hv | hv
      · subst u; subst v; exact hl a
      · subst u; exact ha.1 v hv
      · subst v; rw [hs]; exact ha.1 u hu
      · exact ih ha.2 hu hv

theorem independent_cluster (A : V → V → Bool) (hs : symmetric A) (hl : loopless A)
    (xs : List V) (h : independent A xs) : cluster A xs := by
  intro a b c ha hb hc hab hbc
  unfold linked at *
  rw [independent_no_edge A hs hl xs h ha hb] at hab
  rw [independent_no_edge A hs hl xs h hb hc] at hbc
  simp only [Bool.false_eq_true, or_false] at hab hbc
  exact Or.inl (hab.trans hbc)

theorem filter_positive_of_mem {xs : List V} {p : V → Bool} {a : V}
    (ha : a ∈ xs) (hp : p a = true) : 0 < (xs.filter p).length := by
  have hm := List.mem_filter.mpr ⟨ha,hp⟩
  apply Classical.byContradiction
  intro h
  have hnil := List.length_eq_zero_iff.mp (by omega : (xs.filter p).length = 0)
  rw [hnil] at hm
  contradiction

/-- Scan an independent prefix until the first vertex joined to it. -/
theorem first_edge (A : V → V → Bool) (pre rest : List V)
    (hp : independent A pre) :
    independent A (pre ++ rest) ∨
      ∃ p v q, pre ++ rest = p ++ v :: q ∧ independent A p ∧
        0 < (p.filter (fun w => A w v)).length := by
  induction rest generalizing pre with
  | nil => left; simpa using hp
  | cons a as ih =>
      by_cases h : ∀ w ∈ pre, A w a = false
      · have hp' : independent A (pre ++ [a]) := by
          refine List.pairwise_append.mpr ⟨hp, by simp, ?_⟩
          intro u hu v hv
          have he : v = a := by simpa using hv
          subst v
          exact h u hu
        simpa [List.append_assoc] using ih (pre ++ [a]) hp'
      · right
        refine ⟨pre, a, as, rfl, hp, ?_⟩
        apply Classical.byContradiction
        intro hz
        have hf := List.length_eq_zero_iff.mp (by omega :
          (pre.filter (fun w => A w a)).length = 0)
        apply h
        intro w hw
        have hn := List.filter_eq_nil_iff.mp hf w hw
        cases he : A w a
        · rfl
        · contradiction

theorem child_no_later (A : V → V → Bool) (pre post : List V) (v w x : V)
    (h : ordered A 1 (pre ++ v :: post)) (hw : w ∈ pre) (hx : x ∈ post)
    (hwv : A w v = true) :
    A w x = false := by
  obtain ⟨p,q,he⟩ := List.mem_iff_append.mp hw
  rw [he, List.append_assoc] at h
  have hs : (w :: (q ++ v :: post)).Sublist (p ++ w :: (q ++ v :: post)) :=
    List.sublist_append_right p (w :: (q ++ v :: post))
  have ho := ordered_sublist A 1 hs h
  have hle : ((q ++ v :: post).filter (A w)).length ≤ 1 := ho.1
  cases hax : A w x
  · rfl
  · have hpos := filter_positive_of_mem hx hax
    simp [List.filter_append, List.filter_cons, hwv] at hle
    omega

#print axioms first_edge
#print axioms child_no_later
end Universal

namespace Universal
variable {V : Type}

theorem filter_partition_length (p : V → Bool) (xs : List V) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
      cases h : p a <;> simp [List.filter_cons, h] at * <;> omega

def separated (A : V → V → Bool) (ks rs : List V) : Prop :=
  ∀ a ∈ ks, ∀ b ∈ rs, a ≠ b ∧ A a b = false

theorem cluster_union (A : V → V → Bool) (hs : symmetric A) (ks rs : List V)
    (hk : cluster A ks) (hr : cluster A rs) (hsep : separated A ks rs) :
    cluster A (ks ++ rs) := by
  have nlr : ∀ a ∈ ks, ∀ b ∈ rs, ¬ linked A a b := by
    intro a ha b hb h
    obtain ⟨hne, hno⟩ := hsep a ha b hb
    rcases h with he | he
    · exact hne he
    · rw [hno] at he; contradiction
  have nrl : ∀ a ∈ rs, ∀ b ∈ ks, ¬ linked A a b := by
    intro a ha b hb h
    apply nlr b hb a ha
    rcases h with he | he
    · exact Or.inl he.symm
    · exact Or.inr (by rw [hs]; exact he)
  intro a b c ha hb hc hab hbc
  rcases List.mem_append.mp ha with ha | ha <;>
    rcases List.mem_append.mp hb with hb | hb <;>
    rcases List.mem_append.mp hc with hc | hc
  · exact hk a b c ha hb hc hab hbc
  · exact False.elim (nlr b hb c hc hbc)
  · exact False.elim (nlr a ha b hb hab)
  · exact False.elim (nlr a ha b hb hab)
  · exact False.elim (nrl a ha b hb hab)
  · exact False.elim (nrl a ha b hb hab)
  · exact False.elim (nrl b hb c hc hbc)
  · exact hr a b c ha hb hc hab hbc

theorem pair_cluster (A : V → V → Bool) (hs : symmetric A) (w v : V)
    (h : A w v = true) : cluster A [w,v] := by
  intro a b c ha hb hc _ _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hc
  rcases ha with he | he <;> rcases hc with hf | hf
  · exact Or.inl (he.trans hf.symm)
  · subst a; subst c; exact Or.inr h
  · subst a; subst c; exact Or.inr (by rw [hs]; exact h)
  · exact Or.inl (he.trans hf.symm)

/-- If a list is a non-independent 1-degenerate deletion ordering, remove
    one local star or edge. The retained component is isolated from the
    residual list, and its vertex count pays for at least two thirds of
    the removed vertices. -/
theorem forest_step (A : V → V → Bool) (hs : symmetric A) (hl : loopless A)
    (xs : List V) (h : ordered A 1 xs) (hn : xs.Nodup)
    (hnot : ¬ independent A xs) :
    ∃ ks rs, ks.Nodup ∧ (∀ x ∈ ks, x ∈ xs) ∧ cluster A ks ∧ rs.Sublist xs ∧
      separated A ks rs ∧ rs.length < xs.length ∧
      2*xs.length ≤ 3*ks.length + 2*rs.length := by
  have hspl := first_edge A [] xs (by simp [independent])
  simp only [List.nil_append] at hspl
  rcases hspl with hi | ⟨pre,v,post,he,hpre,hchild⟩
  · exact False.elim (hnot hi)
  subst xs
  let cs := pre.filter (fun w => A w v)
  let ps := pre.filter (fun w => !A w v)
  let ns := post.filter (A v)
  let qs := post.filter (fun w => !A v w)
  have hsum : cs.length + ps.length = pre.length := filter_partition_length (fun w => A w v) pre
  have hsum' : ns.length + qs.length = post.length := filter_partition_length (A v) post
  have hpos : 0 < cs.length := hchild
  have hN := List.pairwise_append.mp (show List.Pairwise (fun a b => a ≠ b) (pre ++ v :: post) from hn)
  have pnd : pre.Nodup := hN.1
  have hsuf := ordered_sublist A 1 (List.sublist_append_right pre (v :: post)) h
  have hns : ns.length ≤ 1 := hsuf.1
  have cs_sub : cs.Sublist pre := List.filter_sublist
  have ps_sub : ps.Sublist pre := List.filter_sublist
  have qs_sub : qs.Sublist post := List.filter_sublist
  have cs_mem (w : V) (hw : w ∈ cs) : w ∈ pre ∧ A w v = true := List.mem_filter.mp hw
  have ps_mem (w : V) (hw : w ∈ ps) : w ∈ pre ∧ A w v = false := by
    have hw' : w ∈ pre ∧ (!A w v) = true := List.mem_filter.mp hw
    exact ⟨hw'.1, by simpa using hw'.2⟩
  have qs_mem (w : V) (hw : w ∈ qs) : w ∈ post ∧ A v w = false := by
    have hw' : w ∈ post ∧ (!A v w) = true := List.mem_filter.mp hw
    exact ⟨hw'.1, by simpa using hw'.2⟩
  have child_sep : separated A cs (ps ++ post) := by
    intro w hw b hb
    obtain ⟨hwpre, hwv⟩ := cs_mem w hw
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨hbpre, hbv⟩ := ps_mem b hb
      have hne : w ≠ b := by
        intro hh; subst b; rw [hwv] at hbv; contradiction
      exact ⟨hne, independent_no_edge A hs hl pre hpre hwpre hbpre⟩
    · exact ⟨hN.2.2 w hwpre b (List.mem_cons.mpr (.inr hb)),
        child_no_later A pre post v w b h hwpre hb hwv⟩
  by_cases hbig : 2 ≤ cs.length
  · refine ⟨cs, ps ++ post, cs_sub.nodup pnd, ?_, ?_, ?_, child_sep, ?_, ?_⟩
    · intro a ha; exact List.mem_append.mpr (.inl (cs_mem a ha).1)
    · exact independent_cluster A hs hl cs (List.Pairwise.sublist cs_sub hpre)
    · exact ps_sub.append ((List.Sublist.refl post).cons v)
    · simp only [List.length_append, List.length_cons]; omega
    · simp only [List.length_append, List.length_cons]; omega
  · have hlen : cs.length = 1 := by omega
    obtain ⟨w,hw⟩ := List.length_eq_one_iff.mp hlen
    have hwm : w ∈ cs := by simp [hw]
    obtain ⟨hwpre, hwv⟩ := cs_mem w hwm
    have hne : w ≠ v := hN.2.2 w hwpre v (by simp)
    refine ⟨[w,v], ps ++ qs, ?_, ?_, pair_cluster A hs w v hwv, ?_, ?_, ?_, ?_⟩
    · simp [List.nodup_cons, hne]
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with ha | ha
      · subst a; exact List.mem_append.mpr (.inl hwpre)
      · subst a; exact List.mem_append.mpr (.inr (by simp))
    · exact ps_sub.append (qs_sub.cons v)
    · intro a ha b hb
      have hb' : b ∈ ps ++ post := by
        rcases List.mem_append.mp hb with hh | hh
        · exact List.mem_append.mpr (.inl hh)
        · exact List.mem_append.mpr (.inr (qs_mem b hh).1)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with ha | ha
      · subst a; exact child_sep w hwm b hb'
      · subst a
        rcases List.mem_append.mp hb with hb | hb
        · obtain ⟨hbpre,hbv⟩ := ps_mem b hb
          exact ⟨(hN.2.2 b hbpre v (by simp)).symm, by rw [hs]; exact hbv⟩
        · obtain ⟨hbpost,hbv⟩ := qs_mem b hb
          exact ⟨(List.nodup_cons.mp hN.2.1).1 |> fun hv hh => hv (hh ▸ hbpost), hbv⟩
    · simp only [List.length_append, List.length_cons]; omega
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega

#print axioms forest_step
end Universal

namespace Universal
variable {V : Type}

/-- Every forest (given a 1-degenerate deletion ordering) retains at least
    two thirds of its vertices as an induced disjoint union of cliques. -/
theorem forest_two_thirds (A : V → V → Bool) (hs : symmetric A) (hl : loopless A)
    (xs : List V) (h : ordered A 1 xs) (hn : xs.Nodup) :
    ∃ ks, ks.Nodup ∧ (∀ a ∈ ks, a ∈ xs) ∧ cluster A ks ∧
      2*xs.length ≤ 3*ks.length := by
  by_cases hi : independent A xs
  · exact ⟨xs, hn, fun _ ha => ha, independent_cluster A hs hl xs hi, by omega⟩
  · obtain ⟨ks,rs,hkn,hks,hkc,hrs,hsep,hsmall,hcount⟩ :=
        forest_step A hs hl xs h hn hi
    obtain ⟨ts,htn,hts,htc,hcount'⟩ :=
        forest_two_thirds A hs hl rs (ordered_sublist A 1 hrs h) (hrs.nodup hn)
    have hsep' : separated A ks ts := by
      intro a ha b hb
      exact hsep a ha b (hts b hb)
    refine ⟨ks ++ ts, ?_, ?_, cluster_union A hs ks ts hkc htc hsep', ?_⟩
    · exact List.pairwise_append.mpr ⟨hkn,htn,fun a ha b hb => (hsep' a ha b hb).1⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hks a ha
      · exact hrs.subset (hts a ha)
    · simp only [List.length_append]; omega
termination_by xs.length
decreasing_by exact hsmall

/-- Universal sharp lower bound, given a 2-degenerate deletion ordering. -/
theorem ordered_two_fifths (A : V → V → Bool) (hs : symmetric A) (hl : loopless A)
    (xs : List V) (h : ordered A 2 xs) (hn : xs.Nodup) :
    ∃ ks, ks.Nodup ∧ (∀ a ∈ ks, a ∈ xs) ∧ cluster A ks ∧
      2*xs.length ≤ 5*ks.length := by
  obtain ⟨is,fs,sp,hi,hf⟩ := ordered_partition A xs h
  obtain ⟨his,hfs⟩ := split_sublist sp
  have hlens := split_length sp
  obtain ⟨cs,hcn,hcs,hcc,hcf⟩ := forest_two_thirds A hs hl fs hf (hfs.nodup hn)
  by_cases hc : cs.length ≤ is.length
  · exact ⟨is, his.nodup hn, fun _ ha => his.subset ha,
      independent_cluster A hs hl is (ordered_zero_independent A is hi), by omega⟩
  · exact ⟨cs, hcn, fun a ha => hfs.subset (hcs a ha), hcc, by omega⟩

#print axioms forest_two_thirds
#print axioms ordered_two_fifths
end Universal

namespace Universal
variable {V : Type}

/-- Standard two-degeneracy on a finite vertex list: every nonempty induced
    subgraph has a vertex of degree at most two. Lists are required to have
    no duplicates, so the filtered length is the vertex degree. -/
def twoDegenerate (A : V → V → Bool) (xs : List V) : Prop :=
  ∀ ys : List V, ys.Nodup → (∀ a ∈ ys, a ∈ xs) → ys ≠ [] →
    ∃ v ∈ ys, (ys.filter (A v)).length ≤ 2

theorem perm_extract (a : V) (p q : List V) :
    (a :: (p ++ q)).Perm (p ++ a :: q) := by
  induction p with
  | nil => exact List.Perm.refl (a :: q)
  | cons x p ih =>
      exact (List.Perm.swap x a (p ++ q)).trans (List.Perm.cons x ih)

theorem degeneracy_ordering (A : V → V → Bool) (xs : List V)
    (hn : xs.Nodup) (hd : twoDegenerate A xs) :
    ∃ ys, ys.Perm xs ∧ ordered A 2 ys := by
  by_cases he : xs = []
  · subst xs
    exact ⟨[], List.Perm.nil, trivial⟩
  · obtain ⟨v,hv,hcount⟩ := hd xs hn (fun _ hx => hx) he
    obtain ⟨p,q,hx⟩ := List.mem_iff_append.mp hv
    let rs := p ++ q
    have hrs : rs.Sublist xs := by
      rw [hx]
      exact (List.Sublist.refl p).append ((List.Sublist.refl q).cons v)
    have hsmall : rs.length < xs.length := by
      rw [hx]
      simp [rs]
    have hd' : twoDegenerate A rs := by
      intro zs hzn hzs hne
      exact hd zs hzn (fun x hx' => hrs.subset (hzs x hx')) hne
    obtain ⟨ys,hp,ho⟩ := degeneracy_ordering A rs (hrs.nodup hn) hd'
    refine ⟨v :: ys, ?_, ?_⟩
    · rw [hx]
      exact (hp.cons v).trans (perm_extract v p q)
    · have h1 := (hp.filter (A v)).length_eq
      have h2 := (hrs.filter (A v)).length_le
      exact ⟨by omega, ho⟩
termination_by xs.length
decreasing_by exact hsmall

/-- Main universal theorem: every finite undirected loop-free 2-degenerate
    graph contains an induced union of cliques of order at least 2n/5.
    Equivalently, 5*|S| ≥ 2*|V| (so |S| ≥ ceil(2n/5)).
    The selected list has no duplicates and consists only of original vertices. -/
theorem two_fifths (A : V → V → Bool)
    (hs : symmetric A) (hl : loopless A) (xs : List V)
    (hn : xs.Nodup) (hd : twoDegenerate A xs) :
    ∃ ks, ks.Nodup ∧ (∀ a ∈ ks, a ∈ xs) ∧ cluster A ks ∧
      2*xs.length ≤ 5*ks.length := by
  obtain ⟨ys,hp,ho⟩ := degeneracy_ordering A xs hn hd
  obtain ⟨ks,hkn,hks,hkc,hcount⟩ :=
    ordered_two_fifths A hs hl ys ho (hp.symm.nodup hn)
  refine ⟨ks,hkn,fun a ha => hp.mem_iff.mp (hks a ha),hkc,?_⟩
  rw [← hp.length_eq]
  exact hcount

#print axioms degeneracy_ordering
#print axioms two_fifths
end Universal
