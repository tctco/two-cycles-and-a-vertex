import GraphRows
namespace Separation

def cloneList (K : List τ) (b : τ → Nat) (M : Nat) : List (τ × Nat) :=
  K.flatMap fun i => (List.range (M * b i)).map (fun r => (i,r))

theorem mem_cloneList (K : List τ) (b : τ → Nat) (M : Nat) (i : τ) (r : Nat) :
    (i,r) ∈ cloneList K b M ↔ i ∈ K ∧ r < M * b i := by
  simp [cloneList,List.mem_flatMap,List.mem_map,Prod.mk.injEq]

theorem cloneList_nodup (K : List τ) (b : τ → Nat) (M : Nat) (nd : K.Nodup) :
    (cloneList K b M).Nodup := by
  induction K with
  | nil => simp [cloneList]
  | cons i K ih =>
    rw [List.nodup_cons] at nd
    simp only [cloneList,List.flatMap_cons,List.Nodup,List.pairwise_append]
    refine ⟨?_,ih nd.2,?_⟩
    · rw [List.pairwise_map]
      apply List.Pairwise.imp _ List.nodup_range
      intro x y neq eq
      exact neq (congrArg Prod.snd eq)
    · intro a ha c hc eq
      obtain ⟨r,hr,ea⟩ := List.mem_map.mp ha
      subst a; subst c
      exact nd.1 ((mem_cloneList K b M i r).mp hc).1

def fibers [DecidableEq τ] (T : List (τ × Nat)) (i : τ) : List Nat :=
  (T.filter fun p => decide (p.1 = i)).map Prod.snd

theorem mem_fibers [DecidableEq τ] (T : List (τ × Nat)) (i : τ) (r : Nat) :
    r ∈ fibers T i ↔ (i,r) ∈ T := by
  simp [fibers,List.mem_map]

theorem cloneList_fibers [DecidableEq τ] (K : List τ) (b : τ → Nat) (M : Nat) (nd : K.Nodup) (i : τ) :
    fibers (cloneList K b M) i = if i ∈ K then List.range (M * b i) else [] := by
  induction K with
  | nil => simp [cloneList,fibers]
  | cons k K ih =>
    rw [List.nodup_cons] at nd
    have tail := ih nd.2
    have e : fibers (cloneList (k::K) b M) i =
        (if k = i then List.range (M * b k) else []) ++ fibers (cloneList K b M) i := by
      unfold fibers cloneList
      rw [List.flatMap_cons,List.filter_append,List.map_append,List.filter_map]
      by_cases eq : k = i <;> simp [Function.comp_def,eq,List.map_map]
    rw [e,tail]
    by_cases eq : k = i
    · subst k
      simp [nd.1]
    · simp [eq,Ne.symm eq]

theorem total_ones (L : List α) : total L (fun _ => 1) = L.length := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [total,List.map_cons,List.sum_cons,List.length_cons] at *; omega

theorem fiber_length_score [DecidableEq τ] (T : List (τ × Nat)) (i : τ) :
    (fibers T i).length = total T (fun p => if p.1 = i then 1 else 0) := by
  rw [total_filter T (fun _ => 1) (fun p => p.1 = i),total_ones]
  simp [fibers]

theorem fiber_total [DecidableEq τ] (K : List τ) (T : List (τ × Nat)) (nd : K.Nodup)
    (covered : ∀ p ∈ T, p.1 ∈ K) :
    total K (fun i => (fibers T i).length) = T.length := by
  have e : total K (fun i => (fibers T i).length) =
      total K (fun i => 1 * total T (fun p => if p.1 = i then 1 else 0)) := by
    apply total_congr_mem
    intro i hi
    rw [Nat.one_mul,fiber_length_score]
  rw [e,load_objective K T Prod.fst (fun _ => 1) (fun _ => 1) nd covered]
  simp [total_ones,Nat.one_mul]

theorem actualFibers_valid [DecidableEq τ] (K : List τ) (b : τ → Nat) (M : Nat) (nd : K.Nodup)
    (T : List (τ × Nat)) (sub : T.Sublist (cloneList K b M)) :
    ValidFibers K b M (fibers T) := by
  intro i hi
  have hh := (sub.filter (fun p => decide (p.1 = i))).map Prod.snd
  change (fibers T i).Sublist (fibers (cloneList K b M) i) at hh
  rw [cloneList_fibers K b M nd i,if_pos hi] at hh
  exact hh

theorem actualFibers_cluster [DecidableEq τ] (K : List τ) (a : τ → τ → Prop)
    (T : List (τ × Nat)) (cl : P3Free (CloneAdj a) T) :
    ClusterFibers K a (fibers T) := by
  intro i hi j hj k hk x hx y hy z hz neq e1 e2
  exact cl (i,x) ((mem_fibers T i x).mp hx)
    (j,y) ((mem_fibers T j y).mp hy) (k,z) ((mem_fibers T k z).mp hz) neq e1 e2

/-- Exact factor upper bound for an actual selection in the finite
clone universe, expressed directly using P3-free graph selections. -/
theorem clone_original_upper [DecidableEq τ] (K : List τ) (a : τ → τ → Prop)
    (sym : ∀ i j, a i j → a j i) (loopless : ∀ i, ¬ a i i)
    (b : τ → Nat) (M D : Nat) (nd : K.Nodup) (hM : K.length ≤ M)
    (stableCap : ∀ p : τ → Prop, ∀ e : DecidablePred p, Stable a K p → @mass τ K b p e ≤ D)
    (T : List (τ × Nat)) (sub : T.Sublist (cloneList K b M)) (cl : P3Free (CloneAdj a) T) :
    T.length ≤ M * D := by
  have cover : ∀ q ∈ T, q.1 ∈ K := by
    intro q hq
    exact ((mem_cloneList K b M q.1 q.2).mp (sub.subset hq)).1
  have hh := blowup_graph_upper K a sym loopless b M D hM (fibers T)
    (actualFibers_valid K b M nd T sub) (actualFibers_cluster K a T cl) stableCap
  rw [fiber_total K T nd cover] at hh
  exact hh

def stableSelection (K : List τ) (b : τ → Nat) (M : Nat) (p : τ → Prop) [DecidablePred p] :
    List (τ × Nat) := (cloneList K b M).filter (fun r => decide (p r.1))

theorem stableSelection_fibers [DecidableEq τ] (K : List τ) (b : τ → Nat) (M : Nat)
    (nd : K.Nodup) (p : τ → Prop) [DecidablePred p] (i : τ) (hi : i ∈ K) :
    fibers (stableSelection K b M p) i = stableFibers b M p i := by
  have hfer : fibers (stableSelection K b M p) i =
      if p i then fibers (cloneList K b M) i else [] := by
    unfold fibers stableSelection
    rw [List.filter_filter]
    by_cases hp : p i
    · simp only [hp,if_pos]
      congr 1
      apply List.filter_congr
      intro x hx
      by_cases he : x.1 = i
      · simp [he,hp]
      · simp [he]
    · simp only [hp,if_neg]
      have hfil : (cloneList K b M).filter
        (fun a => decide (a.1 = i) && decide (p a.1)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx
        simp at hx
        exact hp (by simpa [hx.2.1] using hx.2.2)
      rw [hfil]
      rfl
  rw [hfer,cloneList_fibers K b M nd i,if_pos hi]
  rfl

theorem stableSelection_cluster (K : List τ) (a : τ → τ → Prop)
    (b : τ → Nat) (M : Nat) (p : τ → Prop) [DecidablePred p] (st : Stable a K p) :
    P3Free (CloneAdj a) (stableSelection K b M p) := by
  intro x hx y hy z hz neq xy yz
  have mx := List.mem_filter.mp hx
  have my := List.mem_filter.mp hy
  have ix := ((mem_cloneList K b M x.1 x.2).mp mx.1).1
  have iy := ((mem_cloneList K b M y.1 y.2).mp my.1).1
  exact False.elim (st x.1 ix y.1 iy (of_decide_eq_true mx.2) (of_decide_eq_true my.2) xy)

theorem stableSelection_length [DecidableEq τ] (K : List τ) (b : τ → Nat) (M : Nat)
    (nd : K.Nodup) (p : τ → Prop) [DecidablePred p] :
    (stableSelection K b M p).length = M * mass K b p := by
  let T := stableSelection K b M p
  have cover : ∀ q ∈ T, q.1 ∈ K := fun q hq =>
    ((mem_cloneList K b M q.1 q.2).mp (List.mem_filter.mp hq).1).1
  rw [← fiber_total K T nd cover, ← stable_fibers_total K b M p]
  apply total_congr_mem
  intro i hi
  rw [stableSelection_fibers K b M nd p i hi]

/-- Actual finite graph has maximum cluster cardinality exactly M*D.
All subsets have a sublist representative in its nodup universe. -/
theorem clone_original_exact [DecidableEq τ] (K : List τ) (a : τ → τ → Prop)
    (sym : ∀ i j, a i j → a j i) (loopless : ∀ i, ¬ a i i)
    (b : τ → Nat) (M D : Nat) (nd : K.Nodup) (hM : K.length ≤ M)
    (stableCap : ∀ p : τ → Prop, ∀ e : DecidablePred p, Stable a K p → @mass τ K b p e ≤ D)
    (p : τ → Prop) [DecidablePred p] (st : Stable a K p) (opt : mass K b p = D) :
    (cloneList K b M).Nodup ∧
    (∀ T, T.Sublist (cloneList K b M) → P3Free (CloneAdj a) T → T.length ≤ M*D) ∧
    (∃ T, T.Sublist (cloneList K b M) ∧ P3Free (CloneAdj a) T ∧ T.length = M*D) := by
  refine ⟨cloneList_nodup K b M nd,clone_original_upper K a sym loopless b M D nd hM stableCap,?_⟩
  refine ⟨stableSelection K b M p,List.filter_sublist,stableSelection_cluster K a b M p st,?_⟩
  rw [stableSelection_length K b M nd p,opt]

#print axioms clone_original_exact

def pairList (B : List α) (Q : α → List β) : List (α × β) :=
  B.flatMap fun a => (Q a).map (fun y => (a,y))

theorem mem_pairList (B : List α) (Q : α → List β) (a : α) (y : β) :
    (a,y) ∈ pairList B Q ↔ a ∈ B ∧ y ∈ Q a := by
  simp [pairList,List.mem_flatMap,List.mem_map,Prod.mk.injEq]

theorem pairList_sublist (B : List α) (Q : α → List β) (H : List β)
    (sub : ∀ a ∈ B, (Q a).Sublist H) :
    (pairList B Q).Sublist (pairList B (fun _ => H)) := by
  induction B with
  | nil => simp [pairList]
  | cons a B ih =>
    simp only [pairList,List.flatMap_cons]
    exact ((sub a (by simp)).map _).append (ih (fun b hb => sub b (by simp [hb])))

theorem pairList_nodup (B : List α) (Q : α → List β) (nd : B.Nodup)
    (ndQ : ∀ a ∈ B, (Q a).Nodup) : (pairList B Q).Nodup := by
  induction B with
  | nil => simp [pairList]
  | cons a B ih =>
    rw [List.nodup_cons] at nd
    simp only [pairList,List.flatMap_cons,List.Nodup,List.pairwise_append]
    refine ⟨?_,ih nd.2 (fun b hb => ndQ b (by simp [hb])),?_⟩
    · rw [List.pairwise_map]
      apply List.Pairwise.imp _ (ndQ a (by simp))
      intro x y neq eq
      exact neq (congrArg Prod.snd eq)
    · intro c hc e he eq
      obtain ⟨r,hr,ec⟩ := List.mem_map.mp hc
      subst c; subst e
      exact nd.1 ((mem_pairList B Q a r).mp he).1

theorem total_append (L R : List α) (w : α → Nat) :
    total (L++R) w = total L w + total R w := by
  induction L with
  | nil => simp [total]
  | cons i L ih => simp only [List.cons_append,total,List.map_cons,List.sum_cons] at *; omega

theorem total_flatMap (L : List α) (f : α → List β) (w : β → Nat) :
    total (L.flatMap f) w = total L (fun i => total (f i) w) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.flatMap_cons,total_append,ih]
    rfl

theorem clone_weight (K : List τ) (b d : τ → Nat) (M : Nat) :
    total (cloneList K b M) (fun p => d p.1) = M * total K (fun i => d i * b i) := by
  unfold cloneList
  rw [total_flatMap, ← total_scale]
  apply total_congr_mem
  intro i hi
  have eq : total ((List.range (M * b i)).map (fun r => (i,r))) (fun p => d p.1) =
      total (List.range (M*b i)) (fun _ => d i) := by
    simp [total,List.map_map,Function.comp_def]
  rw [eq]
  have con : (fun _ : Nat => d i) = (fun _ : Nat => d i * 1) := by
    funext x; simp
  rw [con,total_scale,total_ones,List.length_range]
  rw [Nat.mul_comm (d i) (M * b i),Nat.mul_assoc,Nat.mul_comm (b i) (d i)]

def cloneProductWitness (K : List τ) (b : τ → Nat) (M : Nat) (Q : τ → List β) :
    List ((τ × Nat) × β) :=
  pairList (cloneList K b M) (fun a => Q a.1)

theorem cloneProduct_sublist (K : List τ) (b : τ → Nat) (M : Nat) (Q : τ → List β)
    (H : List β) (sub : ∀ i ∈ K, (Q i).Sublist H) :
    (cloneProductWitness K b M Q).Sublist (pairList (cloneList K b M) (fun _ => H)) := by
  apply pairList_sublist
  intro a ha
  exact sub a.1 ((mem_cloneList K b M a.1 a.2).mp ha).1

theorem cloneProduct_cluster (K : List τ) (b : τ → Nat) (M : Nat) (a : τ → τ → Prop)
    (h : β → β → Prop) (Q : τ → List β)
    (clique : ∀ i ∈ K, ∀ x ∈ Q i, ∀ y ∈ Q i, Close h x y)
    (separated : ∀ i j, a i j → ∀ x ∈ Q i, ∀ y ∈ Q j, ¬ Close h x y) :
    P3Free (StrongAdj (CloneAdj a) h) (cloneProductWitness K b M Q) := by
  intro x hx y hy z hz neq e1 e2
  have hx' := (mem_pairList (cloneList K b M) (fun a => Q a.1) x.1 x.2).mp hx
  have hy' := (mem_pairList (cloneList K b M) (fun a => Q a.1) y.1 y.2).mp hy
  have hz' := (mem_pairList (cloneList K b M) (fun a => Q a.1) z.1 z.2).mp hz
  have xy : x.1 = y.1 := by
    rcases e1.2.1 with eq | adj
    · exact eq
    · exact False.elim (separated x.1.1 y.1.1 adj x.2 hx'.2 y.2 hy'.2 e1.2.2)
  have yz : y.1 = z.1 := by
    rcases e2.2.1 with eq | adj
    · exact eq
    · exact False.elim (separated y.1.1 z.1.1 adj y.2 hy'.2 z.2 hz'.2 e2.2.2)
  have xz := xy.trans yz
  have ix : x.1.1 ∈ K := ((mem_cloneList K b M x.1.1 x.1.2).mp hx'.1).1
  have hm : z.2 ∈ Q x.1.1 := by
    rw [xz]
    exact hz'.2
  exact ⟨neq,Or.inl xz,clique x.1.1 ix x.2 hx'.2 z.2 hm⟩

theorem cloneProduct_score (K : List τ) (b : τ → Nat) (M : Nat) (Q : τ → List β)
    (v : β → Nat) :
    total (cloneProductWitness K b M Q) (fun p => v p.2) =
      M * total K (fun i => total (Q i) v * b i) := by
  unfold cloneProductWitness pairList
  rw [total_flatMap]
  have eq : total (cloneList K b M) (fun a => total ((Q a.1).map fun y => (a,y)) (fun p => v p.2)) =
      total (cloneList K b M) (fun a => total (Q a.1) v) := by
    apply total_congr_mem
    intro a ha
    simp [total,List.map_map,Function.comp_def]
  rw [eq]
  exact clone_weight K b (fun i => total (Q i) v) M

theorem sep_symm (h : β → β → Prop) (hs : ∀ x y, h x y → h y x)
    (Q R : List β) : SepAdj h id Q R → SepAdj h id R Q := by
  intro e touch
  obtain ⟨x,hx,y,hy,clos⟩ := touch
  exact e ⟨y,hy,x,hx,close_symm h hs x y clos⟩

theorem sep_loopless (h : β → β → Prop) (Q : List β) (nonempty : Q ≠ []) :
    ¬ SepAdj h id Q Q := by
  intro e
  cases Q with
  | nil => exact nonempty rfl
  | cons x Q => exact e ⟨x,by simp,x,by simp,Or.inl rfl⟩

#print axioms cloneProduct_cluster
#print axioms cloneProduct_score

/-- Separation graph without diagonal loops, including on the ambient
type of all lists; on nonempty cliques the simple and prior definitions
agree. -/
def SimpleSep (h : β → β → Prop) (Q R : List β) : Prop :=
  Q ≠ R ∧ SepAdj h id Q R

theorem simpleSep_symm (h : β → β → Prop) (hs : ∀ x y, h x y → h y x)
    (Q R : List β) : SimpleSep h Q R → SimpleSep h R Q := by
  intro e
  exact ⟨e.1.symm,sep_symm h hs Q R e.2⟩

theorem simpleSep_loopless (h : β → β → Prop) (Q : List β) : ¬ SimpleSep h Q Q := by
  intro e
  exact e.1 rfl

theorem simple_stable_to_sep (h : β → β → Prop) (H : List β) (p : List β → Prop) :
    Stable (SimpleSep h) (allCliques h H) p → Stable (SepAdj h id) (allCliques h H) p := by
  classical
  intro st Q hQ R hR pq pr he
  have ne : Q ≠ R := by
    intro eq
    subst R
    exact sep_loopless h Q ((mem_allCliques h H Q).mp hQ).2.1 he
  exact st Q hQ R hR pq pr ⟨ne,he⟩

theorem sep_stable_to_simple (h : β → β → Prop) (H : List β) (p : List β → Prop) :
    Stable (SepAdj h id) (allCliques h H) p → Stable (SimpleSep h) (allCliques h H) p := by
  intro st Q hQ R hR pq pr e
  exact st Q hQ R hR pq pr e.2

/-- Original finite witness theorem. Given an integer feasible type
load with attained stable capacity D>0, construct a nonempty finite
simple first graph with exact cluster maximum M*D, and an actual
P3-free product selection of score M*sum_Q b_Q v(Q).
Here M = (number of clique types)+1. No row or fiber representation
is an assumption of the theorem. -/
theorem graph_lower_witness {β : Type} [DecidableEq β]
    (h : β → β → Prop) (hs : ∀ x y, h x y → h y x)
    (H : List β) (Hnd : H.Nodup) (v : β → Nat)
    (b : List β → Nat) (D : Nat) (Dpos : 0 < D)
    (stableCap : ∀ p : List β → Prop, ∀ e : DecidablePred p,
      Stable (SepAdj h id) (allCliques h H) p →
        @mass (List β) (allCliques h H) b p e ≤ D)
    (p : List β → Prop) [DecidablePred p]
    (st : Stable (SepAdj h id) (allCliques h H) p)
    (opt : mass (allCliques h H) b p = D) :
    let K := allCliques h H
    let M := K.length + 1
    let G := cloneList K b M
    G.Nodup ∧ G ≠ [] ∧
    (∀ T, T.Sublist G → P3Free (CloneAdj (SimpleSep h)) T → T.length ≤ M*D) ∧
    (∃ T, T.Sublist G ∧ P3Free (CloneAdj (SimpleSep h)) T ∧ T.length = M*D) ∧
    ∃ W, W.Sublist (pairList G (fun _ => H)) ∧ W.Nodup ∧
      P3Free (StrongAdj (CloneAdj (SimpleSep h)) h) W ∧
      total W (fun x => v x.2) = M * total K (fun Q => total Q v * b Q) := by
  classical
  let K := allCliques h H
  let M := K.length+1
  let G := cloneList K b M
  have nd := allCliques_nodup h H
  have mpos : 0 < M := by simp [M]
  have hM : K.length ≤ M := by simp [M]
  have sc : ∀ q : List β → Prop, ∀ e : DecidablePred q,
      Stable (SimpleSep h) K q → @mass (List β) K b q e ≤ D := by
    intro q e a
    exact stableCap q e (simple_stable_to_sep h H q a)
  have exactG := clone_original_exact K (SimpleSep h) (simpleSep_symm h hs)
    (simpleSep_loopless h) b M D nd hM sc p (sep_stable_to_simple h H p st) opt
  have gne : G ≠ [] := by
    intro eg
    obtain ⟨T,sub,cl,eq⟩ := exactG.2.2
    have len := sub.length_le
    change T.length ≤ G.length at len
    rw [eg,List.length_nil,eq] at len
    have pos := Nat.mul_pos mpos Dpos
    omega
  let W := cloneProductWitness K b M id
  have subs : ∀ Q ∈ K, (id Q).Sublist H :=
    fun Q hQ => ((mem_allCliques h H Q).mp hQ).1
  have wsub : W.Sublist (pairList G (fun _ => H)) :=
    cloneProduct_sublist K b M id H subs
  have wn : W.Nodup := wsub.nodup (pairList_nodup G (fun _ => H) exactG.1 (fun _ _ => Hnd))
  have clique : ∀ Q ∈ K, ∀ x ∈ id Q, ∀ y ∈ id Q, Close h x y :=
    fun Q hQ => ((mem_allCliques h H Q).mp hQ).2.2
  have sep : ∀ Q R, SimpleSep h Q R → ∀ x ∈ id Q, ∀ y ∈ id R, ¬ Close h x y := by
    intro Q R e x hx y hy clos
    exact e.2 ⟨x,hx,y,hy,clos⟩
  exact ⟨exactG.1,gne,exactG.2.1,exactG.2.2,W,wsub,wn,
    cloneProduct_cluster K b M (SimpleSep h) h id clique sep,
    cloneProduct_score K b M id v⟩

#print axioms graph_lower_witness
end Separation
