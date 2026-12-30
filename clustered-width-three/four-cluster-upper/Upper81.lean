import Std
namespace WidthThreeFour81
def parents : List (List Nat) :=
  [[0,1,2],[1,2,3],[1,3,4],[1,4,5],[1,5,6],[5,6,7],[6,7,8],[7,8,9],[7,8,9],[6,8,9],[6,7,9],[5,7,8],[1,2,4],[1,4,15],[4,15,16],[4,16,17],[16,17,18],[17,18,19],[17,18,19],[16,18,19],[16,18,19],[1,2,15],[0,2,3],[0,3,25],[3,25,26],[0,3,26],[0,26,28],[0,28,29],[28,29,30],[29,30,31],[29,30,31],[28,30,31],[28,30,31],[0,2,25],[0,25,36],[25,36,37],[25,37,38],[37,38,39],[38,39,40],[38,39,40],[37,39,40],[37,39,40],[0,2,36],[2,36,45],[2,45,46],[45,46,47],[46,47,48],[46,47,48],[45,47,48],[45,47,48],[0,1,3],[0,3,53],[0,53,54],[53,54,55],[53,55,56],[55,56,57],[56,57,58],[56,57,58],[55,57,58],[55,57,58],[0,3,54],[3,54,63],[3,63,64],[63,64,65],[64,65,66],[64,65,66],[63,65,66],[63,65,66],[0,1,53],[1,53,71],[0,1,71],[0,71,73],[0,73,74],[73,74,75],[74,75,76],[74,75,76],[73,75,76],[73,75,76]]
def vs : List Nat := List.range 81
def adj (u v : Nat) : Bool :=
  if u == v then false else
  if u < 3 && v < 3 then true else
  if u < v then (parents[v-3]?.getD []).contains u
  else (parents[u-3]?.getD []).contains v
def clique (s : List Nat) : Bool := s.all fun u => s.all fun v => u == v || adj u v
def A := [10,11,12,13,14,20,21,22,23,24,27,32,33,34,35,41,42,43,44,49,50,51,52,59,60,61,62,67,68,69,70,72,77,78,79,80]
def C := [0,1,2,3,4,5,6,15,16,17,25,26,28,29,36,37,38,45,46,53,54,55,56,63,64,71,73,74]
def D := [7,8,9,18,19,30,31,39,40,47,48,57,58,65,66,75,76]
def neighbors (u : Nat) : List Nat := vs.filter (adj u)
def aNeighbors (u : Nat) : List Nat := A.filter (adj u)
def indep (s : List Nat) : Bool := s.all fun u => s.all fun v => !(adj u v)
def pairOK (g : List Nat) : Bool :=
  g.all fun u => g.all fun v =>
    u == v || (adj u v && (A.filter (fun a => adj a u || adj a v)).length >= 3)
def witness := A ++ [0,3,6,15,26,38,46,56]
def bset (s : Nat) (i : Nat) : Bool := s.testBit i
-- Four expansion steps suffice for detecting components containing at least five vertices.
def nbMask (u : Nat) : Nat := (neighbors u).foldl (fun x i => x ||| (1 <<< i)) 0
def nb : Array Nat := vs.toArray.map nbMask
def step (s r : Nat) : Nat :=
  vs.foldl (fun acc i => if r.testBit i then acc ||| ((nb[i]?.getD 0) &&& s) else acc) r
def reach (s u : Nat) : Nat := (List.range 4).foldl (fun r _ => step s r) (1 <<< u)
def sz (s : Nat) : Nat := (vs.filter (bset s)).length
def legal (s : Nat) : Bool :=
  (vs.foldl (fun (ok, seen) u =>
    if !ok || !s.testBit u || seen.testBit u then (ok, seen)
    else let r := reach s u
         (sz r <= 4, seen ||| r)) (true,0)).1
def encode (s : List Nat) : Nat := s.foldl (fun a u => a ||| (1 <<< u)) 0
def inputOK : Bool := (List.range parents.length).all (fun i =>
  let p := parents[i]?.getD []
  p.length == 3 && p.Nodup && p.all (fun v => v < i+3) && clique p)
theorem parent_triangles : inputOK = true := by native_decide
theorem independent_simplicial : (indep A && A.all (fun u => (neighbors u).length == 3 && clique (neighbors u))) = true := by native_decide
theorem groups_partition : (A ++ C ++ D).mergeSort (· ≤ ·) = vs := by native_decide
theorem excluded_vertices : (D.all fun u => (aNeighbors u).length >= 4) = true := by native_decide
-- A family of forbidden extra sets. Every one independently fails the
-- component-size condition once A is included. Only sufficiency is used.
def forbidden : List (List Nat) := [[1,3],[1,5],[1,6],[1,16],[1,73],[2,45],[2,46],[3,28],[3,63],[3,64],[5,6],[15,16],[15,17],[16,17],[25,37],[25,38],[26,28],[26,29],[28,29],[37,38],[45,46],[53,55],[53,56],[55,56],[63,64],[71,73],[71,74],[73,74],[0,1,2],[0,1,4],[0,1,15],[0,1,25],[0,1,26],[0,1,28],[0,1,29],[0,1,36],[0,1,37],[0,1,45],[0,1,53],[0,1,54],[0,1,55],[0,1,63],[0,1,71],[0,1,74],[0,2,3],[0,2,25],[0,2,26],[0,2,28],[0,2,29],[0,2,37],[0,2,53],[0,2,55],[0,2,63],[0,2,71],[0,2,73],[0,2,74],[0,3,5],[0,3,29],[0,3,37],[0,3,45],[0,3,53],[0,3,55],[0,3,71],[0,3,73],[0,3,74],[0,25,28],[0,25,29],[0,25,45],[0,25,53],[0,25,55],[0,25,63],[0,25,71],[0,25,73],[0,25,74],[0,26,37],[0,26,45],[0,26,53],[0,26,55],[0,26,63],[0,26,71],[0,26,73],[0,26,74],[0,28,36],[0,28,37],[0,28,45],[0,28,53],[0,28,54],[0,28,55],[0,28,63],[0,28,71],[0,28,73],[0,28,74],[0,29,36],[0,29,37],[0,29,45],[0,29,53],[0,29,54],[0,29,55],[0,29,63],[0,29,71],[0,29,73],[0,29,74],[0,36,37],[0,36,38],[0,36,45],[0,36,46],[0,36,55],[0,36,63],[0,36,73],[0,36,74],[0,37,45],[0,37,53],[0,37,54],[0,37,55],[0,37,63],[0,37,71],[0,37,73],[0,37,74],[0,45,53],[0,45,54],[0,45,55],[0,45,63],[0,45,71],[0,45,73],[0,45,74],[0,53,63],[0,53,73],[0,53,74],[0,54,55],[0,54,56],[0,54,63],[0,54,64],[0,54,73],[0,54,74],[0,55,63],[0,55,71],[0,55,73],[0,55,74],[0,63,71],[0,63,73],[0,63,74],[1,2,4],[1,2,15],[1,2,25],[1,2,36],[1,2,53],[1,2,71],[1,4,15],[1,4,17],[1,4,53],[1,4,71],[1,15,53],[1,15,71],[1,53,54],[1,53,71],[2,3,4],[2,3,5],[2,3,15],[2,3,25],[2,3,26],[2,3,36],[2,3,53],[2,3,54],[2,4,5],[2,4,6],[2,4,16],[2,4,17],[2,4,25],[2,15,25],[2,25,26],[2,25,36],[2,36,37],[2,36,38],[3,4,5],[3,4,6],[3,4,15],[3,4,16],[3,4,17],[3,4,53],[3,5,25],[3,5,26],[3,5,53],[3,5,54],[3,25,53],[3,26,53],[3,53,54],[3,53,71],[3,54,55],[3,54,56],[4,5,15],[4,5,16],[4,5,17],[4,6,15],[4,6,16],[4,6,17],[25,36,45],[25,36,46],[36,37,45],[36,37,46],[36,38,45],[36,38,46],[53,54,63],[53,54,64],[54,55,63],[54,55,64],[54,56,63],[54,56,64],[0,2,4,15],[0,2,4,36],[0,2,4,54],[0,2,15,36],[0,2,15,54],[0,2,36,54],[0,3,4,25],[0,3,4,26],[0,3,4,36],[0,3,4,54],[0,3,25,26],[0,3,25,36],[0,3,25,54],[0,3,26,36],[0,3,26,54],[0,3,36,54],[0,25,26,36],[0,25,26,54],[0,25,36,54],[0,26,36,54],[0,36,53,54],[0,36,53,71],[0,36,54,71],[0,53,54,71],[2,4,15,36],[3,4,25,26],[3,4,25,36],[3,4,25,54],[3,4,26,54],[3,25,26,36],[3,25,26,54],[3,25,36,54]]
def forbiddenMasks : List Nat := forbidden.map encode
def avoids (s : Nat) : Bool := forbiddenMasks.all (fun f => s &&& f != f)
def hasLegal (s : Nat) (cs : List Nat) (k : Nat) : Bool :=
  match cs with
  | [] => k == 0
  | u :: us => if k == 0 then true else
      if cs.length < k then false else
      let t := s ||| (1 <<< u)
      (avoids t && hasLegal t us (k-1)) || hasLegal s us k
theorem forbidden_invalid : (forbidden.all (fun s => !(legal (encode (A ++ s))))) = true := by native_decide
theorem no_larger_with_A : hasLegal 0 C 9 = false := by native_decide
theorem legal_witness : legal (encode witness) = true ∧ sz (encode witness) = 44 := by native_decide
#print axioms parent_triangles
#print axioms independent_simplicial
#print axioms groups_partition
#print axioms excluded_vertices
#print axioms forbidden_invalid
#print axioms no_larger_with_A
#print axioms legal_witness
end WidthThreeFour81



