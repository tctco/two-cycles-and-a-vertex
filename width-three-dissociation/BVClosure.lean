import Std.Tactic.BVDecide
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace WidthThreeBV
abbrev B := BitVec 80
abbrev S := BitVec 8
def bot : BitVec 8 := 192#8
def sadd (a b : BitVec 8) : BitVec 8 := if a == bot || b == bot then bot else a+b
def smax (a b : BitVec 8) : BitVec 8 := if a.sle b then b else a
def lane0 (p : BitVec 80) : BitVec 8 := p.extractLsb' 0 8
def lane1 (p : BitVec 80) : BitVec 8 := p.extractLsb' 8 8
def lane2 (p : BitVec 80) : BitVec 8 := p.extractLsb' 16 8
def lane3 (p : BitVec 80) : BitVec 8 := p.extractLsb' 24 8
def lane4 (p : BitVec 80) : BitVec 8 := p.extractLsb' 32 8
def lane5 (p : BitVec 80) : BitVec 8 := p.extractLsb' 40 8
def lane6 (p : BitVec 80) : BitVec 8 := p.extractLsb' 48 8
def lane7 (p : BitVec 80) : BitVec 8 := p.extractLsb' 56 8
def lane8 (p : BitVec 80) : BitVec 8 := p.extractLsb' 64 8
def lane9 (p : BitVec 80) : BitVec 8 := p.extractLsb' 72 8
def member (x : BitVec 80) : Bool :=
  x == 0#80 ||
  x == 1199443617265151973195010#80 ||
  x == 1199351744108726822567170#80 ||
  x == 1175832145414751355273730#80 ||
  x == 910250028886309025660934#80 ||
  x == 910249975762305218035716#80 ||
  x == 910250028885498417692676#80 ||
  x == 910250028886309013292036#80 ||
  x == 1204184863121316408917507#80 ||
  x == 1204184934046430733991427#80 ||
  x == 1204184934047512965350147#80 ||
  x == 9389104785720810273793#80 ||
  x == 1190072959223504872472833#80 ||
  x == 1194685005805875657507073#80 ||
  x == 1180480436973528810782211#80 ||
  x == 910249976039382148235269#80 ||
  x == 910250028885502645551109#80 ||
  x == 910250028886309013356549#80 ||
  x == 1185221682829693246504708#80 ||
  x == 1185313626911232722206468#80 ||
  x == 1208833225606290420858628#80 ||
  x == 13000343451104419299330#80 ||
  x == 906745093823151414051330#80 ||
  x == 910236337942622575395330#80 ||
  x == 1208925819614629174705924#80 ||
  x == 911319887194557778296580#80 ||
  x == 910254208225956816289540#80 ||
  x == 1184147232043915662114820#80 ||
  x == 1203036697416838024314883#80 ||
  x == 1203036697692811231805443#80 ||
  x == 911393673612300709527043#80 ||
  x == 910254496456324445109763#80 ||
  x == 911393673888278128034563#80 ||
  x == 910254496456328656126723#80 ||
  x == 910236193827425875918853#80 ||
  x == 906708199769855018139653#80 ||
  x == 3555609920207528706053#80
def leB (a b : BitVec 80) : Bool :=
  (lane0 a).sle (lane0 b) &&
  (lane1 a).sle (lane1 b) &&
  (lane2 a).sle (lane2 b) &&
  (lane3 a).sle (lane3 b) &&
  (lane4 a).sle (lane4 b) &&
  (lane5 a).sle (lane5 b) &&
  (lane6 a).sle (lane6 b) &&
  (lane7 a).sle (lane7 b) &&
  (lane8 a).sle (lane8 b) &&
  (lane9 a).sle (lane9 b)
def covered (x : BitVec 80) : Bool :=
  leB 0#80 x ||
  leB 1199443617265151973195010#80 x ||
  leB 1199351744108726822567170#80 x ||
  leB 1175832145414751355273730#80 x ||
  leB 910250028886309025660934#80 x ||
  leB 910249975762305218035716#80 x ||
  leB 910250028885498417692676#80 x ||
  leB 910250028886309013292036#80 x ||
  leB 1204184863121316408917507#80 x ||
  leB 1204184934046430733991427#80 x ||
  leB 1204184934047512965350147#80 x ||
  leB 9389104785720810273793#80 x ||
  leB 1190072959223504872472833#80 x ||
  leB 1194685005805875657507073#80 x ||
  leB 1180480436973528810782211#80 x ||
  leB 910249976039382148235269#80 x ||
  leB 910250028885502645551109#80 x ||
  leB 910250028886309013356549#80 x ||
  leB 1185221682829693246504708#80 x ||
  leB 1185313626911232722206468#80 x ||
  leB 1208833225606290420858628#80 x ||
  leB 13000343451104419299330#80 x ||
  leB 906745093823151414051330#80 x ||
  leB 910236337942622575395330#80 x ||
  leB 1208925819614629174705924#80 x ||
  leB 911319887194557778296580#80 x ||
  leB 910254208225956816289540#80 x ||
  leB 1184147232043915662114820#80 x ||
  leB 1203036697416838024314883#80 x ||
  leB 1203036697692811231805443#80 x ||
  leB 911393673612300709527043#80 x ||
  leB 910254496456324445109763#80 x ||
  leB 911393673888278128034563#80 x ||
  leB 910254496456328656126723#80 x ||
  leB 910236193827425875918853#80 x ||
  leB 906708199769855018139653#80 x ||
  leB 3555609920207528706053#80 x
def parB (a b : BitVec 80) : BitVec 80 :=
  let z0 := smax (sadd (lane0 a) (lane0 b)) (bot)
  let z1 := smax (sadd (lane1 a) (lane1 b)) (bot)
  let z2 := smax (sadd (lane2 a) (lane1 b)) (smax (sadd (lane1 a) (lane2 b)) (smax (sadd (lane1 a) (lane1 b)) (bot)))
  let z3 := smax (sadd (lane3 a) (lane3 b)) (bot)
  let z4 := smax (sadd (lane4 a) (lane3 b)) (smax (sadd (lane3 a) (lane4 b)) (smax (sadd (lane3 a) (lane3 b)) (bot)))
  let z5 := smax (sadd (lane5 a) (lane5 b)) (bot)
  let z6 := smax (sadd (lane6 a) (lane5 b)) (smax (sadd (lane5 a) (lane6 b)) (smax (sadd (lane5 a) (lane5 b)) (bot)))
  let z7 := smax (sadd (lane7 a) (lane7 b)) (bot)
  let z8 := smax (sadd (lane8 a) (lane8 b)) (bot)
  let z9 := smax (sadd (lane9 a) (lane9 b)) (bot)
  z9 ++ z8 ++ z7 ++ z6 ++ z5 ++ z4 ++ z3 ++ z2 ++ z1 ++ z0
def introB (a b c : BitVec 80) : BitVec 80 :=
  let z0 := smax (sadd 3#8 (sadd (lane6 a) (sadd (lane5 b) (lane5 c)))) (smax (sadd 3#8 (sadd (lane5 a) (sadd (lane6 b) (lane5 c)))) (smax (sadd 3#8 (sadd (lane5 a) (sadd (lane5 b) (lane6 c)))) (smax (sadd 3#8 (sadd (lane5 a) (sadd (lane5 b) (lane5 c)))) (smax (sadd 254#8 (sadd (lane0 a) (sadd (lane0 b) (lane0 c)))) (bot)))))
  let z1 := smax (sadd 254#8 (sadd (lane0 a) (sadd (lane1 b) (lane1 c)))) (bot)
  let z2 := smax (sadd 3#8 (sadd (lane5 a) (sadd (lane8 b) (lane8 c)))) (smax (sadd 254#8 (sadd (lane0 a) (sadd (lane2 b) (lane1 c)))) (smax (sadd 254#8 (sadd (lane0 a) (sadd (lane1 b) (lane2 c)))) (smax (sadd 254#8 (sadd (lane0 a) (sadd (lane1 b) (lane1 c)))) (bot))))
  let z3 := smax (sadd 254#8 (sadd (lane1 a) (sadd (lane0 b) (lane3 c)))) (bot)
  let z4 := smax (sadd 3#8 (sadd (lane8 a) (sadd (lane5 b) (lane9 c)))) (smax (sadd 254#8 (sadd (lane2 a) (sadd (lane0 b) (lane3 c)))) (smax (sadd 254#8 (sadd (lane1 a) (sadd (lane0 b) (lane4 c)))) (smax (sadd 254#8 (sadd (lane1 a) (sadd (lane0 b) (lane3 c)))) (bot))))
  let z5 := smax (sadd 254#8 (sadd (lane3 a) (sadd (lane3 b) (lane0 c)))) (bot)
  let z6 := smax (sadd 3#8 (sadd (lane9 a) (sadd (lane9 b) (lane5 c)))) (smax (sadd 254#8 (sadd (lane4 a) (sadd (lane3 b) (lane0 c)))) (smax (sadd 254#8 (sadd (lane3 a) (sadd (lane4 b) (lane0 c)))) (smax (sadd 254#8 (sadd (lane3 a) (sadd (lane3 b) (lane0 c)))) (bot))))
  let z7 := smax (sadd 254#8 (sadd (lane1 a) (sadd (lane1 b) (lane7 c)))) (bot)
  let z8 := smax (sadd 254#8 (sadd (lane3 a) (sadd (lane7 b) (lane1 c)))) (bot)
  let z9 := smax (sadd 254#8 (sadd (lane7 a) (sadd (lane3 b) (lane3 c)))) (bot)
  z9 ++ z8 ++ z7 ++ z6 ++ z5 ++ z4 ++ z3 ++ z2 ++ z1 ++ z0
theorem parCover (a b : BitVec 80) (ha : member a = true) (hb : member b = true) :
    covered (parB a b) = true := by
  unfold member at ha hb
  unfold covered parB leB lane0 lane1 lane2 lane3 lane4 lane5 lane6 lane7 lane8 lane9 sadd smax bot
  bv_decide (config := { timeout := 90, maxSteps := 10000000 })
#print axioms parCover

theorem introCover (a b c : BitVec 80) (ha : member a = true) (hb : member b = true) (hc : member c = true) :
    covered (introB a b c) = true := by
  unfold member at ha hb hc
  unfold covered introB leB lane0 lane1 lane2 lane3 lane4 lane5 lane6 lane7 lane8 lane9 sadd smax bot
  bv_decide (config := { timeout := 90, maxSteps := 10000000 })
#print axioms introCover
end WidthThreeBV
