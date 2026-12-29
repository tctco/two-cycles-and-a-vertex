import Std
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace StackedSeventyFour

def parents : Array (List Nat) := #[[0,1,2],[1,2,3],[1,2,4],[1,4,5],[4,5,6],[5,6,7],[5,7,8],[7,8,9],[7,9,10],[9,10,11],[10,11,12],[10,11,13],[9,11,12],[5,6,8],[4,6,7],[4,7,17],[4,6,17],[6,17,19],[6,19,20],[19,20,21],[20,21,22],[20,21,23],[19,21,22],[0,2,3],[2,3,26],[0,2,26],[0,26,28],[0,28,29],[28,29,30],[29,30,31],[29,31,32],[31,32,33],[31,33,34],[33,34,35],[34,35,36],[34,35,37],[33,35,36],[29,30,32],[28,30,31],[28,31,41],[28,30,41],[30,41,43],[30,43,44],[43,44,45],[44,45,46],[44,45,47],[43,45,46],[0,1,3],[0,3,50],[3,50,51],[3,51,52],[51,52,53],[52,53,54],[52,54,55],[54,55,56],[54,56,57],[56,57,58],[57,58,59],[57,58,60],[56,58,59],[52,53,55],[51,53,54],[51,54,64],[51,53,64],[53,64,66],[53,66,67],[66,67,68],[67,68,69],[67,68,70],[66,68,69],[0,1,50]]
def adjacency : Array Nat := #[9444736343440957112334, 9444734091639197270141, 469762107, 16888498803965975, 917742, 66518, 3867058, 397168, 67296, 40352, 31616, 63104, 44544, 23552, 11264, 6656, 352, 1835216, 131216, 41025616, 32112704, 64487488, 45613056, 24117248, 11534336, 6815744, 939524109, 67108876, 15396987994117, 1115953299457, 64878433796097, 6663373324288, 1129039527936, 676994220032, 530428461056, 1058709438464, 747324309504, 395136991232, 188978561024, 111669149696, 5905580032, 30789815238656, 2201439174656, 688295621165056, 538761771352064, 1081920515473408, 765260092932096, 404620279021568, 193514046488576, 114349209288704, 9444739721138731483147, 129159859613265297417, 9361857725396418568, 544239748769401274376, 55896426775108911104, 9471070016360153088, 5679039130114195456, 4449556431842050048, 8881098465174618112, 6269010681299730432, 3314649325744685056, 1585267068834414592, 936748722493063168, 49539595901075456, 258283690429511630848, 18467010272032718848, 5773842154070158082048, 4519461305258094886912, 9075807091464354136064, 6419466937650923962368, 3394200909562557497344, 1623313478486440542208, 959230691832896684032, 1125899906842627]
def vertices : List Nat := List.range 74
def A : List Nat := [14,15,16,18,24,25,27,38,39,40,42,48,49,61,62,63,65,71,72,73]
def excluded : List Nat := []
def blocks : List (List Nat) := [[11,12,13],[21,22,23],[35,36,37],[45,46,47],[58,59,60],[68,69,70],[7,8,9,10],[6,17,19,20],[0,26,28,29],[31,32,33,34],[30,41,43,44],[3,50,51,52],[54,55,56,57],[53,64,66,67],[1,2,4,5]]
def W : List Nat := [3,5,10,13,14,15,16,17,19,23,24,25,27,29,34,37,38,39,40,42,43,47,48,49,52,57,60,61,62,64,65,68,71,72,73]
def witnessComponents : List (List Nat) := [[3,27,52],[5,16],[10,13,14],[15],[17,19,25],[23,24],[29,40],[34,37,38],[39],[42],[43,49],[47,48],[57,60,61],[62],[64,65],[68,71,72],[73]]
def edge (u v : Nat) : Bool := adjacency[u]!.testBit v
def parentEdge (u v : Nat) : Bool :=
  if u == v then false
  else if max u v < 3 then true
  else parents[max u v - 3]!.contains (min u v)
def clique (S : List Nat) : Bool :=
  S.all (fun u => S.all (fun v => u == v || edge u v))
def neighborList (v : Nat) : List Nat := vertices.filter (edge v)

def faceCheck : List (List Nat) → Nat → List (List Nat) → Bool
  | [], _, _ => true
  | [a,b,c]::ps, v, F =>
    a < b && b < c && c < v && F.contains [a,b,c] &&
      faceCheck ps (v+1) ([a,b,v]::[a,c,v]::[b,c,v]::F.filter (· != [a,b,c]))
  | _::_, _, _ => false

theorem parentsLength : parents.size = 71 := by native_decide
theorem facialConstruction : faceCheck parents.toList 3 [[0,1,2]] = true := by native_decide
theorem adjacencyMatches : vertices.all (fun u => vertices.all (fun v => edge u v == parentEdge u v)) = true := by native_decide
theorem graphSimple : vertices.all (fun u => !edge u u && vertices.all (fun v => edge u v == edge v u)) = true := by native_decide
theorem partition :
    A.length = 20 ∧ excluded.length = 0 ∧ blocks.length = 15 ∧
    vertices.all (fun v => ((A ++ excluded ++ blocks.flatten).filter (· == v)).length == 1) = true := by native_decide
theorem simplicialIndependent : A.all (fun v => A.all (fun w => !edge v w) && clique (neighborList v)) = true := by native_decide
theorem excludedCertificate : excluded.all (fun v => (A.filter (edge v)).length >= 3) = true := by native_decide
theorem blockCertificate :
    blocks.all (fun B => B.all (fun u => B.all (fun v =>
      u == v || ((edge u v || A.any (fun w => edge u w && edge v w)) && (A.filter (fun w => edge u w || edge v w)).length >= 2)))) = true := by native_decide
theorem witnessSize : W.length = 35 := by native_decide
theorem witnessPartition :
    witnessComponents.flatten.length = W.length ∧
    vertices.all (fun v => (witnessComponents.flatten.filter (· == v)).length == (W.filter (· == v)).length) = true := by native_decide
theorem witnessComponentsOK :
    witnessComponents.all (fun C => C.length <= 3 &&
      C.all (fun u => witnessComponents.all (fun D => C == D || D.all (fun v => !edge u v)))) = true := by native_decide
theorem rootOmitted : W.all (fun v => v >= 3) = true := by native_decide
theorem blockUpper (a b : Nat) (ha : a ≤ 20) (hb : b ≤ 15) : a+b ≤ 35 := by omega
theorem familyBound (r selected : Nat) (h : selected ≤ 35*r) :
    74*selected ≤ 35*(74*r) := by omega
#print axioms parentsLength
#print axioms facialConstruction
#print axioms adjacencyMatches
#print axioms graphSimple
#print axioms partition
#print axioms simplicialIndependent
#print axioms excludedCertificate
#print axioms blockCertificate
#print axioms witnessSize
#print axioms witnessPartition
#print axioms witnessComponentsOK
#print axioms rootOmitted
#print axioms blockUpper
#print axioms familyBound
end StackedSeventyFour
