import Std
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace StackedHundred

def parents : Array (List Nat) := #[[0,1,2],[1,2,3],[1,2,4],[1,4,5],[4,5,6],[5,6,7],[5,7,8],[7,8,9],[7,9,10],[9,10,11],[10,11,12],[10,12,13],[12,13,14],[12,14,15],[14,15,16],[15,16,17],[15,16,18],[14,16,17],[10,11,13],[9,11,12],[9,12,22],[9,11,22],[11,22,24],[11,24,25],[24,25,26],[25,26,27],[25,26,28],[24,26,27],[5,6,8],[4,6,7],[4,7,32],[4,6,32],[6,32,34],[6,34,35],[34,35,36],[35,36,37],[35,37,38],[37,38,39],[37,39,40],[39,40,41],[40,41,42],[40,41,43],[39,41,42],[35,36,38],[34,36,37],[34,37,47],[34,36,47],[36,47,49],[36,49,50],[49,50,51],[50,51,52],[50,51,53],[49,51,52],[0,2,3],[0,3,56],[3,56,57],[3,57,58],[57,58,59],[58,59,60],[57,59,60],[59,60,62],[59,60,63],[59,63,64],[63,64,65],[64,65,66],[64,65,67],[64,67,68],[64,65,68],[65,68,70],[68,70,71],[68,70,72],[65,70,71],[63,64,66],[57,59,62],[0,2,56],[0,1,3],[1,3,78],[0,1,78],[0,78,80],[0,80,81],[80,81,82],[81,82,83],[80,82,83],[82,83,85],[82,83,86],[82,86,87],[86,87,88],[87,88,89],[87,88,90],[87,90,91],[87,88,91],[88,91,93],[91,93,94],[91,93,95],[88,93,94],[86,87,89],[80,82,85]]
def adjacency : Array Nat := #[8915828135830672277241870,2115620184325601055735933,151115799509422684766267,906695445574882449948695,30064771310,2147484630,126701535666,12884905840,2147485408,29367712,2128768,123745920,12709376,2153472,1291264,1011712,2019328,1425408,753664,360448,212992,11264,58726912,4198912,1312819712,1027606528,2063599616,1459617792,771751936,369098752,218103808,352,60129542352,4294967440,985407231623248,71421011165248,4152219762950208,426455892754432,72258529787904,43327630082048,33947421507584,67757404061696,47828755808256,25288767438848,12094627905536,7146825580544,377957122048,1970548175273984,140892107177984,44050919754563584,34480753366532096,69242912990298112,48976645947654144,25895697857380352,12384898975268864,7318349394477056,151116159797392874405901,75564565082159850717193,4251398048237748232,75630930126268782346248,35596451454736400384,2017612633061982208,75568960595396164321280,37914400139748466229248,40114174370538330259456,22975996204557549961216,37991069419804821553152,1014570924054025338880,18502084305930680270848,461168601842738790400,35768236758922820583424,25124465428392409300992,13281655733070877163520,6198106008766409342976,3578668350299653013504,101457092405402533888,5332261958806667264,72057594037927941,4231240368651202111471627,302231454903657293676554,633881212933271877347681763331,35361080223727903360155649,634438225504659317739927633921,298604677444813406152425472,16924961474604808445886464,633918387402225027194803978240,318049040327495101798399606784,336502084038092801521114677248,192736625569521100065056227328,318692188863530084519343292416,8510837770086989389931479040,155206732425404551965477699584,3868562622766813359059763200,300045717021794044128675233792,210759291688335991801575899136,111414603535684224740921180160,51993481649985971545763217408,30020045952670471666303762432,851083777008698938993147904,44730255325741279464128512]
def vertices : List Nat := List.range 100
def A : List Nat := [19,20,21,23,29,30,31,33,44,45,46,48,54,55,61,69,73,74,75,76,77,79,84,92,96,97,98,99]
def excluded : List Nat := []
def blocks : List (List Nat) := [[16,17,18],[26,27,28],[41,42,43],[51,52,53],[7,8,9,10],[12,13,14,15],[11,22,24,25],[6,32,34,35],[37,38,39,40],[36,47,49,50],[3,56,57,58],[59,60,62,63],[64,65,66,67],[68,70,71,72],[0,78,80,81],[82,83,85,86],[87,88,89,90],[91,93,94,95],[1,2,4,5]]
def W : List Nat := [5,10,15,18,19,20,21,23,25,28,29,30,31,33,35,40,43,44,45,46,48,50,53,54,55,58,61,63,67,69,72,73,74,75,76,77,79,81,84,86,90,92,95,96,97,98,99]
def witnessComponents : List (List Nat) := [[5,31],[10,21],[15,18,19],[20],[23],[25,28,29],[30],[33],[35,46],[40,43,44],[45],[48],[50,53,54],[55],[58,61],[63,75],[67,69],[72,73],[74],[76],[77],[79],[81,84],[86,98],[90,92],[95,96],[97],[99]]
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

theorem parentsLength : parents.size = 97 := by native_decide
theorem facialConstruction : faceCheck parents.toList 3 [[0,1,2]] = true := by native_decide
theorem adjacencyMatches : vertices.all (fun u => vertices.all (fun v => edge u v == parentEdge u v)) = true := by native_decide
theorem graphSimple : vertices.all (fun u => !edge u u && vertices.all (fun v => edge u v == edge v u)) = true := by native_decide
theorem partition :
    A.length = 28 ∧ excluded.length = 0 ∧ blocks.length = 19 ∧
    vertices.all (fun v => ((A ++ excluded ++ blocks.flatten).filter (· == v)).length == 1) = true := by native_decide
theorem simplicialIndependent : A.all (fun v => A.all (fun w => !edge v w) && clique (neighborList v)) = true := by native_decide
theorem excludedCertificate : excluded.all (fun v => (A.filter (edge v)).length >= 3) = true := by native_decide
theorem blockCertificate :
    blocks.all (fun B => B.all (fun u => B.all (fun v =>
      u == v || ((edge u v || A.any (fun w => edge u w && edge v w)) && (A.filter (fun w => edge u w || edge v w)).length >= 2)))) = true := by native_decide
theorem witnessSize : W.length = 47 := by native_decide
theorem witnessPartition :
    witnessComponents.flatten.length = W.length ∧
    vertices.all (fun v => (witnessComponents.flatten.filter (· == v)).length == (W.filter (· == v)).length) = true := by native_decide
theorem witnessComponentsOK :
    witnessComponents.all (fun C => C.length <= 3 &&
      C.all (fun u => witnessComponents.all (fun D => C == D || D.all (fun v => !edge u v)))) = true := by native_decide
theorem rootOmitted : W.all (fun v => v >= 3) = true := by native_decide
theorem blockUpper (a b : Nat) (ha : a ≤ 28) (hb : b ≤ 19) : a+b ≤ 47 := by omega
theorem familyBound (r selected : Nat) (h : selected ≤ 47*r) :
    100*selected ≤ 47*(100*r) := by omega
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
end StackedHundred
