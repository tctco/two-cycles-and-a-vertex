import Std.Tactic.BVDecide

namespace TriangleCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def valid (x : BitVec 19) : Bool :=
  (!(x.getLsbD 0 && x.getLsbD 1 && x.getLsbD 2)) &&
  (!(x.getLsbD 0 && x.getLsbD 1 && x.getLsbD 3)) &&
  (!(x.getLsbD 0 && x.getLsbD 1 && x.getLsbD 5)) &&
  (!(x.getLsbD 0 && x.getLsbD 3 && x.getLsbD 7)) &&
  (!(x.getLsbD 0 && x.getLsbD 3 && x.getLsbD 8)) &&
  (!(x.getLsbD 0 && x.getLsbD 4 && x.getLsbD 5)) &&
  (!(x.getLsbD 0 && x.getLsbD 4 && x.getLsbD 8)) &&
  (!(x.getLsbD 0 && x.getLsbD 4 && x.getLsbD 9)) &&
  (!(x.getLsbD 1 && x.getLsbD 2 && x.getLsbD 4)) &&
  (!(x.getLsbD 1 && x.getLsbD 2 && x.getLsbD 6)) &&
  (!(x.getLsbD 1 && x.getLsbD 3 && x.getLsbD 4)) &&
  (!(x.getLsbD 1 && x.getLsbD 4 && x.getLsbD 8)) &&
  (!(x.getLsbD 1 && x.getLsbD 4 && x.getLsbD 9)) &&
  (!(x.getLsbD 1 && x.getLsbD 5 && x.getLsbD 6)) &&
  (!(x.getLsbD 1 && x.getLsbD 5 && x.getLsbD 9)) &&
  (!(x.getLsbD 1 && x.getLsbD 5 && x.getLsbD 10)) &&
  (!(x.getLsbD 2 && x.getLsbD 4 && x.getLsbD 5)) &&
  (!(x.getLsbD 2 && x.getLsbD 5 && x.getLsbD 9)) &&
  (!(x.getLsbD 2 && x.getLsbD 5 && x.getLsbD 10)) &&
  (!(x.getLsbD 2 && x.getLsbD 6 && x.getLsbD 10)) &&
  (!(x.getLsbD 2 && x.getLsbD 6 && x.getLsbD 11)) &&
  (!(x.getLsbD 3 && x.getLsbD 4 && x.getLsbD 5)) &&
  (!(x.getLsbD 3 && x.getLsbD 4 && x.getLsbD 7)) &&
  (!(x.getLsbD 3 && x.getLsbD 4 && x.getLsbD 9)) &&
  (!(x.getLsbD 3 && x.getLsbD 7 && x.getLsbD 12)) &&
  (!(x.getLsbD 3 && x.getLsbD 8 && x.getLsbD 9)) &&
  (!(x.getLsbD 3 && x.getLsbD 8 && x.getLsbD 12)) &&
  (!(x.getLsbD 3 && x.getLsbD 8 && x.getLsbD 13)) &&
  (!(x.getLsbD 4 && x.getLsbD 5 && x.getLsbD 6)) &&
  (!(x.getLsbD 4 && x.getLsbD 5 && x.getLsbD 8)) &&
  (!(x.getLsbD 4 && x.getLsbD 5 && x.getLsbD 10)) &&
  (!(x.getLsbD 4 && x.getLsbD 7 && x.getLsbD 8)) &&
  (!(x.getLsbD 4 && x.getLsbD 8 && x.getLsbD 12)) &&
  (!(x.getLsbD 4 && x.getLsbD 8 && x.getLsbD 13)) &&
  (!(x.getLsbD 4 && x.getLsbD 9 && x.getLsbD 10)) &&
  (!(x.getLsbD 4 && x.getLsbD 9 && x.getLsbD 13)) &&
  (!(x.getLsbD 4 && x.getLsbD 9 && x.getLsbD 14)) &&
  (!(x.getLsbD 5 && x.getLsbD 6 && x.getLsbD 9)) &&
  (!(x.getLsbD 5 && x.getLsbD 6 && x.getLsbD 11)) &&
  (!(x.getLsbD 5 && x.getLsbD 8 && x.getLsbD 9)) &&
  (!(x.getLsbD 5 && x.getLsbD 9 && x.getLsbD 13)) &&
  (!(x.getLsbD 5 && x.getLsbD 9 && x.getLsbD 14)) &&
  (!(x.getLsbD 5 && x.getLsbD 10 && x.getLsbD 11)) &&
  (!(x.getLsbD 5 && x.getLsbD 10 && x.getLsbD 14)) &&
  (!(x.getLsbD 5 && x.getLsbD 10 && x.getLsbD 15)) &&
  (!(x.getLsbD 6 && x.getLsbD 9 && x.getLsbD 10)) &&
  (!(x.getLsbD 6 && x.getLsbD 10 && x.getLsbD 14)) &&
  (!(x.getLsbD 6 && x.getLsbD 10 && x.getLsbD 15)) &&
  (!(x.getLsbD 6 && x.getLsbD 11 && x.getLsbD 15)) &&
  (!(x.getLsbD 7 && x.getLsbD 8 && x.getLsbD 9)) &&
  (!(x.getLsbD 7 && x.getLsbD 8 && x.getLsbD 13)) &&
  (!(x.getLsbD 7 && x.getLsbD 12 && x.getLsbD 13)) &&
  (!(x.getLsbD 7 && x.getLsbD 12 && x.getLsbD 16)) &&
  (!(x.getLsbD 8 && x.getLsbD 9 && x.getLsbD 10)) &&
  (!(x.getLsbD 8 && x.getLsbD 9 && x.getLsbD 12)) &&
  (!(x.getLsbD 8 && x.getLsbD 9 && x.getLsbD 14)) &&
  (!(x.getLsbD 8 && x.getLsbD 12 && x.getLsbD 16)) &&
  (!(x.getLsbD 8 && x.getLsbD 13 && x.getLsbD 14)) &&
  (!(x.getLsbD 8 && x.getLsbD 13 && x.getLsbD 16)) &&
  (!(x.getLsbD 8 && x.getLsbD 13 && x.getLsbD 17)) &&
  (!(x.getLsbD 9 && x.getLsbD 10 && x.getLsbD 11)) &&
  (!(x.getLsbD 9 && x.getLsbD 10 && x.getLsbD 13)) &&
  (!(x.getLsbD 9 && x.getLsbD 10 && x.getLsbD 15)) &&
  (!(x.getLsbD 9 && x.getLsbD 12 && x.getLsbD 13)) &&
  (!(x.getLsbD 9 && x.getLsbD 13 && x.getLsbD 16)) &&
  (!(x.getLsbD 9 && x.getLsbD 13 && x.getLsbD 17)) &&
  (!(x.getLsbD 9 && x.getLsbD 14 && x.getLsbD 15)) &&
  (!(x.getLsbD 9 && x.getLsbD 14 && x.getLsbD 17)) &&
  (!(x.getLsbD 9 && x.getLsbD 14 && x.getLsbD 18)) &&
  (!(x.getLsbD 10 && x.getLsbD 11 && x.getLsbD 14)) &&
  (!(x.getLsbD 10 && x.getLsbD 13 && x.getLsbD 14)) &&
  (!(x.getLsbD 10 && x.getLsbD 14 && x.getLsbD 17)) &&
  (!(x.getLsbD 10 && x.getLsbD 14 && x.getLsbD 18)) &&
  (!(x.getLsbD 10 && x.getLsbD 15 && x.getLsbD 18)) &&
  (!(x.getLsbD 11 && x.getLsbD 14 && x.getLsbD 15)) &&
  (!(x.getLsbD 11 && x.getLsbD 15 && x.getLsbD 18)) &&
  (!(x.getLsbD 12 && x.getLsbD 13 && x.getLsbD 14)) &&
  (!(x.getLsbD 12 && x.getLsbD 13 && x.getLsbD 17)) &&
  (!(x.getLsbD 12 && x.getLsbD 16 && x.getLsbD 17)) &&
  (!(x.getLsbD 13 && x.getLsbD 14 && x.getLsbD 15)) &&
  (!(x.getLsbD 13 && x.getLsbD 14 && x.getLsbD 16)) &&
  (!(x.getLsbD 13 && x.getLsbD 14 && x.getLsbD 18)) &&
  (!(x.getLsbD 13 && x.getLsbD 17 && x.getLsbD 18)) &&
  (!(x.getLsbD 14 && x.getLsbD 15 && x.getLsbD 17)) &&
  (!(x.getLsbD 14 && x.getLsbD 16 && x.getLsbD 17)) &&
  (!(x.getLsbD 15 && x.getLsbD 17 && x.getLsbD 18)) &&
  (!(x.getLsbD 16 && x.getLsbD 17 && x.getLsbD 18))

def weight (p : BitVec 7) : BitVec 8 :=
  if p = (1 : BitVec 7) then 9 else
  if p = (5 : BitVec 7) then 9 else
  if p = (9 : BitVec 7) then 12 else
  if p = (13 : BitVec 7) then 9 else
  if p = (17 : BitVec 7) then 5 else
  if p = (25 : BitVec 7) then 12 else
  if p = (33 : BitVec 7) then 12 else
  if p = (49 : BitVec 7) then 12 else
  if p = (65 : BitVec 7) then 9 else
  if p = (76 : BitVec 7) then 0 else
  if p = (97 : BitVec 7) then 9 else
  if p = (100 : BitVec 7) then 0 else 3

def demand (p : BitVec 7) : BitVec 8 :=
  if p = 1 then 60 else if p = 3 ∨ p = 5 ∨ p = 9 ∨ p = 17 ∨ p = 33 ∨ p = 65 then 56 else if p.getLsbD 0 then 54 else 0

def out0 (x : BitVec 19) := weight ((if x.getLsbD 9 then (1 : BitVec 7) else 0) + (if x.getLsbD 14 then (2 : BitVec 7) else 0) + (if x.getLsbD 10 then (4 : BitVec 7) else 0) + (if x.getLsbD 5 then (8 : BitVec 7) else 0) + (if x.getLsbD 4 then (16 : BitVec 7) else 0) + (if x.getLsbD 8 then (32 : BitVec 7) else 0) + (if x.getLsbD 13 then (64 : BitVec 7) else 0))
def in0 (x : BitVec 19) := weight ((if x.getLsbD 14 then (1 : BitVec 7) else 0) + (if x.getLsbD 9 then (2 : BitVec 7) else 0) + (if x.getLsbD 13 then (4 : BitVec 7) else 0) + (if x.getLsbD 17 then (8 : BitVec 7) else 0) + (if x.getLsbD 18 then (16 : BitVec 7) else 0) + (if x.getLsbD 15 then (32 : BitVec 7) else 0) + (if x.getLsbD 10 then (64 : BitVec 7) else 0))
def out1 (x : BitVec 19) := weight ((if x.getLsbD 9 then (1 : BitVec 7) else 0) + (if x.getLsbD 10 then (2 : BitVec 7) else 0) + (if x.getLsbD 5 then (4 : BitVec 7) else 0) + (if x.getLsbD 4 then (8 : BitVec 7) else 0) + (if x.getLsbD 8 then (16 : BitVec 7) else 0) + (if x.getLsbD 13 then (32 : BitVec 7) else 0) + (if x.getLsbD 14 then (64 : BitVec 7) else 0))
def in1 (x : BitVec 19) := weight ((if x.getLsbD 10 then (1 : BitVec 7) else 0) + (if x.getLsbD 9 then (2 : BitVec 7) else 0) + (if x.getLsbD 14 then (4 : BitVec 7) else 0) + (if x.getLsbD 15 then (8 : BitVec 7) else 0) + (if x.getLsbD 11 then (16 : BitVec 7) else 0) + (if x.getLsbD 6 then (32 : BitVec 7) else 0) + (if x.getLsbD 5 then (64 : BitVec 7) else 0))
def out2 (x : BitVec 19) := weight ((if x.getLsbD 9 then (1 : BitVec 7) else 0) + (if x.getLsbD 5 then (2 : BitVec 7) else 0) + (if x.getLsbD 4 then (4 : BitVec 7) else 0) + (if x.getLsbD 8 then (8 : BitVec 7) else 0) + (if x.getLsbD 13 then (16 : BitVec 7) else 0) + (if x.getLsbD 14 then (32 : BitVec 7) else 0) + (if x.getLsbD 10 then (64 : BitVec 7) else 0))
def in2 (x : BitVec 19) := weight ((if x.getLsbD 5 then (1 : BitVec 7) else 0) + (if x.getLsbD 9 then (2 : BitVec 7) else 0) + (if x.getLsbD 10 then (4 : BitVec 7) else 0) + (if x.getLsbD 6 then (8 : BitVec 7) else 0) + (if x.getLsbD 2 then (16 : BitVec 7) else 0) + (if x.getLsbD 1 then (32 : BitVec 7) else 0) + (if x.getLsbD 4 then (64 : BitVec 7) else 0))
def out3 (x : BitVec 19) := weight ((if x.getLsbD 9 then (1 : BitVec 7) else 0) + (if x.getLsbD 4 then (2 : BitVec 7) else 0) + (if x.getLsbD 8 then (4 : BitVec 7) else 0) + (if x.getLsbD 13 then (8 : BitVec 7) else 0) + (if x.getLsbD 14 then (16 : BitVec 7) else 0) + (if x.getLsbD 10 then (32 : BitVec 7) else 0) + (if x.getLsbD 5 then (64 : BitVec 7) else 0))
def in3 (x : BitVec 19) := weight ((if x.getLsbD 4 then (1 : BitVec 7) else 0) + (if x.getLsbD 9 then (2 : BitVec 7) else 0) + (if x.getLsbD 5 then (4 : BitVec 7) else 0) + (if x.getLsbD 1 then (8 : BitVec 7) else 0) + (if x.getLsbD 0 then (16 : BitVec 7) else 0) + (if x.getLsbD 3 then (32 : BitVec 7) else 0) + (if x.getLsbD 8 then (64 : BitVec 7) else 0))
def out4 (x : BitVec 19) := weight ((if x.getLsbD 9 then (1 : BitVec 7) else 0) + (if x.getLsbD 8 then (2 : BitVec 7) else 0) + (if x.getLsbD 13 then (4 : BitVec 7) else 0) + (if x.getLsbD 14 then (8 : BitVec 7) else 0) + (if x.getLsbD 10 then (16 : BitVec 7) else 0) + (if x.getLsbD 5 then (32 : BitVec 7) else 0) + (if x.getLsbD 4 then (64 : BitVec 7) else 0))
def in4 (x : BitVec 19) := weight ((if x.getLsbD 8 then (1 : BitVec 7) else 0) + (if x.getLsbD 9 then (2 : BitVec 7) else 0) + (if x.getLsbD 4 then (4 : BitVec 7) else 0) + (if x.getLsbD 3 then (8 : BitVec 7) else 0) + (if x.getLsbD 7 then (16 : BitVec 7) else 0) + (if x.getLsbD 12 then (32 : BitVec 7) else 0) + (if x.getLsbD 13 then (64 : BitVec 7) else 0))
def out5 (x : BitVec 19) := weight ((if x.getLsbD 9 then (1 : BitVec 7) else 0) + (if x.getLsbD 13 then (2 : BitVec 7) else 0) + (if x.getLsbD 14 then (4 : BitVec 7) else 0) + (if x.getLsbD 10 then (8 : BitVec 7) else 0) + (if x.getLsbD 5 then (16 : BitVec 7) else 0) + (if x.getLsbD 4 then (32 : BitVec 7) else 0) + (if x.getLsbD 8 then (64 : BitVec 7) else 0))
def in5 (x : BitVec 19) := weight ((if x.getLsbD 13 then (1 : BitVec 7) else 0) + (if x.getLsbD 9 then (2 : BitVec 7) else 0) + (if x.getLsbD 8 then (4 : BitVec 7) else 0) + (if x.getLsbD 12 then (8 : BitVec 7) else 0) + (if x.getLsbD 16 then (16 : BitVec 7) else 0) + (if x.getLsbD 17 then (32 : BitVec 7) else 0) + (if x.getLsbD 14 then (64 : BitVec 7) else 0))
def centerDemand (x : BitVec 19) := demand ((if x.getLsbD 9 then (1 : BitVec 7) else 0) + (if x.getLsbD 14 then (2 : BitVec 7) else 0) + (if x.getLsbD 10 then (4 : BitVec 7) else 0) + (if x.getLsbD 5 then (8 : BitVec 7) else 0) + (if x.getLsbD 4 then (16 : BitVec 7) else 0) + (if x.getLsbD 8 then (32 : BitVec 7) else 0) + (if x.getLsbD 13 then (64 : BitVec 7) else 0))

def left (x : BitVec 19) : BitVec 8 := centerDemand x + in0 x + in1 x + in2 x + in3 x + in4 x + in5 x
def right (x : BitVec 19) : BitVec 8 := 24 + out0 x + out1 x + out2 x + out3 x + out4 x + out5 x

theorem local_certificate (x : BitVec 19) (h : valid x = true) : left x ≤ right x := by
  unfold valid at h
  unfold left right centerDemand out0 out1 out2 out3 out4 out5 in0 in1 in2 in3 in4 in5 weight demand
  bv_decide

theorem weight_bound (p : BitVec 7) : (weight p).toNat ≤ 12 := by
  unfold weight
  repeat' first | split | decide

theorem demand_bound (p : BitVec 7) : (demand p).toNat ≤ 60 := by
  unfold demand
  repeat' first | split | decide

theorem local_nat (x : BitVec 19) (h : valid x = true) :
    (centerDemand x).toNat + (in0 x).toNat + (in1 x).toNat + (in2 x).toNat + (in3 x).toNat + (in4 x).toNat + (in5 x).toNat ≤
    24 + (out0 x).toNat + (out1 x).toNat + (out2 x).toNat + (out3 x).toNat + (out4 x).toNat + (out5 x).toNat := by
  have H := local_certificate x h
  change (left x).toNat ≤ (right x).toNat at H
  have Hd : (centerDemand x).toNat ≤ 60 := demand_bound _
  have Hin0 : (in0 x).toNat ≤ 12 := weight_bound _
  have Hin1 : (in1 x).toNat ≤ 12 := weight_bound _
  have Hin2 : (in2 x).toNat ≤ 12 := weight_bound _
  have Hin3 : (in3 x).toNat ≤ 12 := weight_bound _
  have Hin4 : (in4 x).toNat ≤ 12 := weight_bound _
  have Hin5 : (in5 x).toNat ≤ 12 := weight_bound _
  have Hout0 : (out0 x).toNat ≤ 12 := weight_bound _
  have Hout1 : (out1 x).toNat ≤ 12 := weight_bound _
  have Hout2 : (out2 x).toNat ≤ 12 := weight_bound _
  have Hout3 : (out3 x).toNat ≤ 12 := weight_bound _
  have Hout4 : (out4 x).toNat ≤ 12 := weight_bound _
  have Hout5 : (out5 x).toNat ≤ 12 := weight_bound _

  have inEq0 : (centerDemand x + in0 x).toNat = (centerDemand x).toNat + (in0 x).toNat := by
    rw [BitVec.toNat_add_of_lt]
    omega
  have inEq1 : (centerDemand x + in0 x + in1 x).toNat = (centerDemand x).toNat + (in0 x).toNat + (in1 x).toNat := by
    rw [BitVec.toNat_add_of_lt]
    · rw [inEq0]
    · rw [inEq0]; omega
  have inEq2 : (centerDemand x + in0 x + in1 x + in2 x).toNat = (centerDemand x).toNat + (in0 x).toNat + (in1 x).toNat + (in2 x).toNat := by
    rw [BitVec.toNat_add_of_lt]
    · rw [inEq1]
    · rw [inEq1]; omega
  have inEq3 : (centerDemand x + in0 x + in1 x + in2 x + in3 x).toNat = (centerDemand x).toNat + (in0 x).toNat + (in1 x).toNat + (in2 x).toNat + (in3 x).toNat := by
    rw [BitVec.toNat_add_of_lt]
    · rw [inEq2]
    · rw [inEq2]; omega
  have inEq4 : (centerDemand x + in0 x + in1 x + in2 x + in3 x + in4 x).toNat = (centerDemand x).toNat + (in0 x).toNat + (in1 x).toNat + (in2 x).toNat + (in3 x).toNat + (in4 x).toNat := by
    rw [BitVec.toNat_add_of_lt]
    · rw [inEq3]
    · rw [inEq3]; omega
  have inEq5 : (centerDemand x + in0 x + in1 x + in2 x + in3 x + in4 x + in5 x).toNat = (centerDemand x).toNat + (in0 x).toNat + (in1 x).toNat + (in2 x).toNat + (in3 x).toNat + (in4 x).toNat + (in5 x).toNat := by
    rw [BitVec.toNat_add_of_lt]
    · rw [inEq4]
    · rw [inEq4]; omega
  have H24 : (24 : BitVec 8).toNat = 24 := rfl
  have outEq0 : ((24 : BitVec 8) + out0 x).toNat = 24 + (out0 x).toNat := by
    rw [BitVec.toNat_add_of_lt]
    · rw [H24]
    · rw [H24]; omega
  have outEq1 : ((24 : BitVec 8) + out0 x + out1 x).toNat = 24 + (out0 x).toNat + (out1 x).toNat := by
    rw [BitVec.toNat_add_of_lt]
    · rw [outEq0]
    · rw [outEq0]; omega
  have outEq2 : ((24 : BitVec 8) + out0 x + out1 x + out2 x).toNat = 24 + (out0 x).toNat + (out1 x).toNat + (out2 x).toNat := by
    rw [BitVec.toNat_add_of_lt]
    · rw [outEq1]
    · rw [outEq1]; omega
  have outEq3 : ((24 : BitVec 8) + out0 x + out1 x + out2 x + out3 x).toNat = 24 + (out0 x).toNat + (out1 x).toNat + (out2 x).toNat + (out3 x).toNat := by
    rw [BitVec.toNat_add_of_lt]
    · rw [outEq2]
    · rw [outEq2]; omega
  have outEq4 : ((24 : BitVec 8) + out0 x + out1 x + out2 x + out3 x + out4 x).toNat = 24 + (out0 x).toNat + (out1 x).toNat + (out2 x).toNat + (out3 x).toNat + (out4 x).toNat := by
    rw [BitVec.toNat_add_of_lt]
    · rw [outEq3]
    · rw [outEq3]; omega
  have outEq5 : ((24 : BitVec 8) + out0 x + out1 x + out2 x + out3 x + out4 x + out5 x).toNat = 24 + (out0 x).toNat + (out1 x).toNat + (out2 x).toNat + (out3 x).toNat + (out4 x).toNat + (out5 x).toNat := by
    rw [BitVec.toNat_add_of_lt]
    · rw [outEq4]
    · rw [outEq4]; omega
  unfold left right at H
  rw [inEq5, outEq5] at H
  exact H

#print axioms local_nat
end TriangleCertificate

namespace TriangleCertificate

abbrev Point := Int × Int
def near (p q : Point) : Bool :=
  (p.1 + (1) == q.1 && p.2 + (0) == q.2) || (p.1 + (0) == q.1 && p.2 + (1) == q.2) || (p.1 + (-1) == q.1 && p.2 + (1) == q.2) || (p.1 + (-1) == q.1 && p.2 + (0) == q.2) || (p.1 + (0) == q.1 && p.2 + (-1) == q.2) || (p.1 + (1) == q.1 && p.2 + (-1) == q.2)
def clusterColor (c : Point → Bool) : Prop :=
  ∀ p q r : Point, near p q = true → near q r = true → near p r = false → p ≠ r →
    (!(c p && c q && c r)) = true
def mask (c : Point → Bool) : BitVec 19 := BitVec.ofBoolListLE [c ((-2 : Int), (0 : Int)), c ((-2 : Int), (1 : Int)), c ((-2 : Int), (2 : Int)), c ((-1 : Int), (-1 : Int)), c ((-1 : Int), (0 : Int)), c ((-1 : Int), (1 : Int)), c ((-1 : Int), (2 : Int)), c ((0 : Int), (-2 : Int)), c ((0 : Int), (-1 : Int)), c ((0 : Int), (0 : Int)), c ((0 : Int), (1 : Int)), c ((0 : Int), (2 : Int)), c ((1 : Int), (-2 : Int)), c ((1 : Int), (-1 : Int)), c ((1 : Int), (0 : Int)), c ((1 : Int), (1 : Int)), c ((2 : Int), (-2 : Int)), c ((2 : Int), (-1 : Int)), c ((2 : Int), (0 : Int))]
theorem mask_valid (c : Point → Bool) (h : clusterColor c) : valid (mask c) = true := by
  have H0 := h ((-2 : Int), (0 : Int)) ((-2 : Int), (1 : Int)) ((-2 : Int), (2 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C0 : (!(c ((-2 : Int), (0 : Int)) && c ((-2 : Int), (1 : Int)) && c ((-2 : Int), (2 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H0
  have H1 := h ((-2 : Int), (1 : Int)) ((-2 : Int), (0 : Int)) ((-1 : Int), (-1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C1 : (!(c ((-2 : Int), (0 : Int)) && c ((-2 : Int), (1 : Int)) && c ((-1 : Int), (-1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H1
  have H2 := h ((-2 : Int), (0 : Int)) ((-2 : Int), (1 : Int)) ((-1 : Int), (1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C2 : (!(c ((-2 : Int), (0 : Int)) && c ((-2 : Int), (1 : Int)) && c ((-1 : Int), (1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H2
  have H3 := h ((-2 : Int), (0 : Int)) ((-1 : Int), (-1 : Int)) ((0 : Int), (-2 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C3 : (!(c ((-2 : Int), (0 : Int)) && c ((-1 : Int), (-1 : Int)) && c ((0 : Int), (-2 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H3
  have H4 := h ((-2 : Int), (0 : Int)) ((-1 : Int), (-1 : Int)) ((0 : Int), (-1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C4 : (!(c ((-2 : Int), (0 : Int)) && c ((-1 : Int), (-1 : Int)) && c ((0 : Int), (-1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H4
  have H5 := h ((-2 : Int), (0 : Int)) ((-1 : Int), (0 : Int)) ((-1 : Int), (1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C5 : (!(c ((-2 : Int), (0 : Int)) && c ((-1 : Int), (0 : Int)) && c ((-1 : Int), (1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H5
  have H6 := h ((-2 : Int), (0 : Int)) ((-1 : Int), (0 : Int)) ((0 : Int), (-1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C6 : (!(c ((-2 : Int), (0 : Int)) && c ((-1 : Int), (0 : Int)) && c ((0 : Int), (-1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H6
  have H7 := h ((-2 : Int), (0 : Int)) ((-1 : Int), (0 : Int)) ((0 : Int), (0 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C7 : (!(c ((-2 : Int), (0 : Int)) && c ((-1 : Int), (0 : Int)) && c ((0 : Int), (0 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H7
  have H8 := h ((-2 : Int), (2 : Int)) ((-2 : Int), (1 : Int)) ((-1 : Int), (0 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C8 : (!(c ((-2 : Int), (1 : Int)) && c ((-2 : Int), (2 : Int)) && c ((-1 : Int), (0 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H8
  have H9 := h ((-2 : Int), (1 : Int)) ((-2 : Int), (2 : Int)) ((-1 : Int), (2 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C9 : (!(c ((-2 : Int), (1 : Int)) && c ((-2 : Int), (2 : Int)) && c ((-1 : Int), (2 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H9
  have H10 := h ((-2 : Int), (1 : Int)) ((-1 : Int), (0 : Int)) ((-1 : Int), (-1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C10 : (!(c ((-2 : Int), (1 : Int)) && c ((-1 : Int), (-1 : Int)) && c ((-1 : Int), (0 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H10
  have H11 := h ((-2 : Int), (1 : Int)) ((-1 : Int), (0 : Int)) ((0 : Int), (-1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C11 : (!(c ((-2 : Int), (1 : Int)) && c ((-1 : Int), (0 : Int)) && c ((0 : Int), (-1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H11
  have H12 := h ((-2 : Int), (1 : Int)) ((-1 : Int), (0 : Int)) ((0 : Int), (0 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C12 : (!(c ((-2 : Int), (1 : Int)) && c ((-1 : Int), (0 : Int)) && c ((0 : Int), (0 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H12
  have H13 := h ((-2 : Int), (1 : Int)) ((-1 : Int), (1 : Int)) ((-1 : Int), (2 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C13 : (!(c ((-2 : Int), (1 : Int)) && c ((-1 : Int), (1 : Int)) && c ((-1 : Int), (2 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H13
  have H14 := h ((-2 : Int), (1 : Int)) ((-1 : Int), (1 : Int)) ((0 : Int), (0 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C14 : (!(c ((-2 : Int), (1 : Int)) && c ((-1 : Int), (1 : Int)) && c ((0 : Int), (0 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H14
  have H15 := h ((-2 : Int), (1 : Int)) ((-1 : Int), (1 : Int)) ((0 : Int), (1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C15 : (!(c ((-2 : Int), (1 : Int)) && c ((-1 : Int), (1 : Int)) && c ((0 : Int), (1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H15
  have H16 := h ((-2 : Int), (2 : Int)) ((-1 : Int), (1 : Int)) ((-1 : Int), (0 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C16 : (!(c ((-2 : Int), (2 : Int)) && c ((-1 : Int), (0 : Int)) && c ((-1 : Int), (1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H16
  have H17 := h ((-2 : Int), (2 : Int)) ((-1 : Int), (1 : Int)) ((0 : Int), (0 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C17 : (!(c ((-2 : Int), (2 : Int)) && c ((-1 : Int), (1 : Int)) && c ((0 : Int), (0 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H17
  have H18 := h ((-2 : Int), (2 : Int)) ((-1 : Int), (1 : Int)) ((0 : Int), (1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C18 : (!(c ((-2 : Int), (2 : Int)) && c ((-1 : Int), (1 : Int)) && c ((0 : Int), (1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H18
  have H19 := h ((-2 : Int), (2 : Int)) ((-1 : Int), (2 : Int)) ((0 : Int), (1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C19 : (!(c ((-2 : Int), (2 : Int)) && c ((-1 : Int), (2 : Int)) && c ((0 : Int), (1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H19
  have H20 := h ((-2 : Int), (2 : Int)) ((-1 : Int), (2 : Int)) ((0 : Int), (2 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C20 : (!(c ((-2 : Int), (2 : Int)) && c ((-1 : Int), (2 : Int)) && c ((0 : Int), (2 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H20
  have H21 := h ((-1 : Int), (-1 : Int)) ((-1 : Int), (0 : Int)) ((-1 : Int), (1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C21 : (!(c ((-1 : Int), (-1 : Int)) && c ((-1 : Int), (0 : Int)) && c ((-1 : Int), (1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H21
  have H22 := h ((-1 : Int), (0 : Int)) ((-1 : Int), (-1 : Int)) ((0 : Int), (-2 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C22 : (!(c ((-1 : Int), (-1 : Int)) && c ((-1 : Int), (0 : Int)) && c ((0 : Int), (-2 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H22
  have H23 := h ((-1 : Int), (-1 : Int)) ((-1 : Int), (0 : Int)) ((0 : Int), (0 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C23 : (!(c ((-1 : Int), (-1 : Int)) && c ((-1 : Int), (0 : Int)) && c ((0 : Int), (0 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H23
  have H24 := h ((-1 : Int), (-1 : Int)) ((0 : Int), (-2 : Int)) ((1 : Int), (-2 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C24 : (!(c ((-1 : Int), (-1 : Int)) && c ((0 : Int), (-2 : Int)) && c ((1 : Int), (-2 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H24
  have H25 := h ((-1 : Int), (-1 : Int)) ((0 : Int), (-1 : Int)) ((0 : Int), (0 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C25 : (!(c ((-1 : Int), (-1 : Int)) && c ((0 : Int), (-1 : Int)) && c ((0 : Int), (0 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H25
  have H26 := h ((-1 : Int), (-1 : Int)) ((0 : Int), (-1 : Int)) ((1 : Int), (-2 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C26 : (!(c ((-1 : Int), (-1 : Int)) && c ((0 : Int), (-1 : Int)) && c ((1 : Int), (-2 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H26
  have H27 := h ((-1 : Int), (-1 : Int)) ((0 : Int), (-1 : Int)) ((1 : Int), (-1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C27 : (!(c ((-1 : Int), (-1 : Int)) && c ((0 : Int), (-1 : Int)) && c ((1 : Int), (-1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H27
  have H28 := h ((-1 : Int), (0 : Int)) ((-1 : Int), (1 : Int)) ((-1 : Int), (2 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C28 : (!(c ((-1 : Int), (0 : Int)) && c ((-1 : Int), (1 : Int)) && c ((-1 : Int), (2 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H28
  have H29 := h ((-1 : Int), (1 : Int)) ((-1 : Int), (0 : Int)) ((0 : Int), (-1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C29 : (!(c ((-1 : Int), (0 : Int)) && c ((-1 : Int), (1 : Int)) && c ((0 : Int), (-1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H29
  have H30 := h ((-1 : Int), (0 : Int)) ((-1 : Int), (1 : Int)) ((0 : Int), (1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C30 : (!(c ((-1 : Int), (0 : Int)) && c ((-1 : Int), (1 : Int)) && c ((0 : Int), (1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H30
  have H31 := h ((-1 : Int), (0 : Int)) ((0 : Int), (-1 : Int)) ((0 : Int), (-2 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C31 : (!(c ((-1 : Int), (0 : Int)) && c ((0 : Int), (-2 : Int)) && c ((0 : Int), (-1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H31
  have H32 := h ((-1 : Int), (0 : Int)) ((0 : Int), (-1 : Int)) ((1 : Int), (-2 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C32 : (!(c ((-1 : Int), (0 : Int)) && c ((0 : Int), (-1 : Int)) && c ((1 : Int), (-2 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H32
  have H33 := h ((-1 : Int), (0 : Int)) ((0 : Int), (-1 : Int)) ((1 : Int), (-1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C33 : (!(c ((-1 : Int), (0 : Int)) && c ((0 : Int), (-1 : Int)) && c ((1 : Int), (-1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H33
  have H34 := h ((-1 : Int), (0 : Int)) ((0 : Int), (0 : Int)) ((0 : Int), (1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C34 : (!(c ((-1 : Int), (0 : Int)) && c ((0 : Int), (0 : Int)) && c ((0 : Int), (1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H34
  have H35 := h ((-1 : Int), (0 : Int)) ((0 : Int), (0 : Int)) ((1 : Int), (-1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C35 : (!(c ((-1 : Int), (0 : Int)) && c ((0 : Int), (0 : Int)) && c ((1 : Int), (-1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H35
  have H36 := h ((-1 : Int), (0 : Int)) ((0 : Int), (0 : Int)) ((1 : Int), (0 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C36 : (!(c ((-1 : Int), (0 : Int)) && c ((0 : Int), (0 : Int)) && c ((1 : Int), (0 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H36
  have H37 := h ((-1 : Int), (2 : Int)) ((-1 : Int), (1 : Int)) ((0 : Int), (0 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C37 : (!(c ((-1 : Int), (1 : Int)) && c ((-1 : Int), (2 : Int)) && c ((0 : Int), (0 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H37
  have H38 := h ((-1 : Int), (1 : Int)) ((-1 : Int), (2 : Int)) ((0 : Int), (2 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C38 : (!(c ((-1 : Int), (1 : Int)) && c ((-1 : Int), (2 : Int)) && c ((0 : Int), (2 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H38
  have H39 := h ((-1 : Int), (1 : Int)) ((0 : Int), (0 : Int)) ((0 : Int), (-1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C39 : (!(c ((-1 : Int), (1 : Int)) && c ((0 : Int), (-1 : Int)) && c ((0 : Int), (0 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H39
  have H40 := h ((-1 : Int), (1 : Int)) ((0 : Int), (0 : Int)) ((1 : Int), (-1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C40 : (!(c ((-1 : Int), (1 : Int)) && c ((0 : Int), (0 : Int)) && c ((1 : Int), (-1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H40
  have H41 := h ((-1 : Int), (1 : Int)) ((0 : Int), (0 : Int)) ((1 : Int), (0 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C41 : (!(c ((-1 : Int), (1 : Int)) && c ((0 : Int), (0 : Int)) && c ((1 : Int), (0 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H41
  have H42 := h ((-1 : Int), (1 : Int)) ((0 : Int), (1 : Int)) ((0 : Int), (2 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C42 : (!(c ((-1 : Int), (1 : Int)) && c ((0 : Int), (1 : Int)) && c ((0 : Int), (2 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H42
  have H43 := h ((-1 : Int), (1 : Int)) ((0 : Int), (1 : Int)) ((1 : Int), (0 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C43 : (!(c ((-1 : Int), (1 : Int)) && c ((0 : Int), (1 : Int)) && c ((1 : Int), (0 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H43
  have H44 := h ((-1 : Int), (1 : Int)) ((0 : Int), (1 : Int)) ((1 : Int), (1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C44 : (!(c ((-1 : Int), (1 : Int)) && c ((0 : Int), (1 : Int)) && c ((1 : Int), (1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H44
  have H45 := h ((-1 : Int), (2 : Int)) ((0 : Int), (1 : Int)) ((0 : Int), (0 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C45 : (!(c ((-1 : Int), (2 : Int)) && c ((0 : Int), (0 : Int)) && c ((0 : Int), (1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H45
  have H46 := h ((-1 : Int), (2 : Int)) ((0 : Int), (1 : Int)) ((1 : Int), (0 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C46 : (!(c ((-1 : Int), (2 : Int)) && c ((0 : Int), (1 : Int)) && c ((1 : Int), (0 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H46
  have H47 := h ((-1 : Int), (2 : Int)) ((0 : Int), (1 : Int)) ((1 : Int), (1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C47 : (!(c ((-1 : Int), (2 : Int)) && c ((0 : Int), (1 : Int)) && c ((1 : Int), (1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H47
  have H48 := h ((-1 : Int), (2 : Int)) ((0 : Int), (2 : Int)) ((1 : Int), (1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C48 : (!(c ((-1 : Int), (2 : Int)) && c ((0 : Int), (2 : Int)) && c ((1 : Int), (1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H48
  have H49 := h ((0 : Int), (-2 : Int)) ((0 : Int), (-1 : Int)) ((0 : Int), (0 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C49 : (!(c ((0 : Int), (-2 : Int)) && c ((0 : Int), (-1 : Int)) && c ((0 : Int), (0 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H49
  have H50 := h ((0 : Int), (-2 : Int)) ((0 : Int), (-1 : Int)) ((1 : Int), (-1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C50 : (!(c ((0 : Int), (-2 : Int)) && c ((0 : Int), (-1 : Int)) && c ((1 : Int), (-1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H50
  have H51 := h ((0 : Int), (-2 : Int)) ((1 : Int), (-2 : Int)) ((1 : Int), (-1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C51 : (!(c ((0 : Int), (-2 : Int)) && c ((1 : Int), (-2 : Int)) && c ((1 : Int), (-1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H51
  have H52 := h ((0 : Int), (-2 : Int)) ((1 : Int), (-2 : Int)) ((2 : Int), (-2 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C52 : (!(c ((0 : Int), (-2 : Int)) && c ((1 : Int), (-2 : Int)) && c ((2 : Int), (-2 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H52
  have H53 := h ((0 : Int), (-1 : Int)) ((0 : Int), (0 : Int)) ((0 : Int), (1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C53 : (!(c ((0 : Int), (-1 : Int)) && c ((0 : Int), (0 : Int)) && c ((0 : Int), (1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H53
  have H54 := h ((0 : Int), (0 : Int)) ((0 : Int), (-1 : Int)) ((1 : Int), (-2 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C54 : (!(c ((0 : Int), (-1 : Int)) && c ((0 : Int), (0 : Int)) && c ((1 : Int), (-2 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H54
  have H55 := h ((0 : Int), (-1 : Int)) ((0 : Int), (0 : Int)) ((1 : Int), (0 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C55 : (!(c ((0 : Int), (-1 : Int)) && c ((0 : Int), (0 : Int)) && c ((1 : Int), (0 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H55
  have H56 := h ((0 : Int), (-1 : Int)) ((1 : Int), (-2 : Int)) ((2 : Int), (-2 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C56 : (!(c ((0 : Int), (-1 : Int)) && c ((1 : Int), (-2 : Int)) && c ((2 : Int), (-2 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H56
  have H57 := h ((0 : Int), (-1 : Int)) ((1 : Int), (-1 : Int)) ((1 : Int), (0 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C57 : (!(c ((0 : Int), (-1 : Int)) && c ((1 : Int), (-1 : Int)) && c ((1 : Int), (0 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H57
  have H58 := h ((0 : Int), (-1 : Int)) ((1 : Int), (-1 : Int)) ((2 : Int), (-2 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C58 : (!(c ((0 : Int), (-1 : Int)) && c ((1 : Int), (-1 : Int)) && c ((2 : Int), (-2 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H58
  have H59 := h ((0 : Int), (-1 : Int)) ((1 : Int), (-1 : Int)) ((2 : Int), (-1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C59 : (!(c ((0 : Int), (-1 : Int)) && c ((1 : Int), (-1 : Int)) && c ((2 : Int), (-1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H59
  have H60 := h ((0 : Int), (0 : Int)) ((0 : Int), (1 : Int)) ((0 : Int), (2 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C60 : (!(c ((0 : Int), (0 : Int)) && c ((0 : Int), (1 : Int)) && c ((0 : Int), (2 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H60
  have H61 := h ((0 : Int), (1 : Int)) ((0 : Int), (0 : Int)) ((1 : Int), (-1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C61 : (!(c ((0 : Int), (0 : Int)) && c ((0 : Int), (1 : Int)) && c ((1 : Int), (-1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H61
  have H62 := h ((0 : Int), (0 : Int)) ((0 : Int), (1 : Int)) ((1 : Int), (1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C62 : (!(c ((0 : Int), (0 : Int)) && c ((0 : Int), (1 : Int)) && c ((1 : Int), (1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H62
  have H63 := h ((0 : Int), (0 : Int)) ((1 : Int), (-1 : Int)) ((1 : Int), (-2 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C63 : (!(c ((0 : Int), (0 : Int)) && c ((1 : Int), (-2 : Int)) && c ((1 : Int), (-1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H63
  have H64 := h ((0 : Int), (0 : Int)) ((1 : Int), (-1 : Int)) ((2 : Int), (-2 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C64 : (!(c ((0 : Int), (0 : Int)) && c ((1 : Int), (-1 : Int)) && c ((2 : Int), (-2 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H64
  have H65 := h ((0 : Int), (0 : Int)) ((1 : Int), (-1 : Int)) ((2 : Int), (-1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C65 : (!(c ((0 : Int), (0 : Int)) && c ((1 : Int), (-1 : Int)) && c ((2 : Int), (-1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H65
  have H66 := h ((0 : Int), (0 : Int)) ((1 : Int), (0 : Int)) ((1 : Int), (1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C66 : (!(c ((0 : Int), (0 : Int)) && c ((1 : Int), (0 : Int)) && c ((1 : Int), (1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H66
  have H67 := h ((0 : Int), (0 : Int)) ((1 : Int), (0 : Int)) ((2 : Int), (-1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C67 : (!(c ((0 : Int), (0 : Int)) && c ((1 : Int), (0 : Int)) && c ((2 : Int), (-1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H67
  have H68 := h ((0 : Int), (0 : Int)) ((1 : Int), (0 : Int)) ((2 : Int), (0 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C68 : (!(c ((0 : Int), (0 : Int)) && c ((1 : Int), (0 : Int)) && c ((2 : Int), (0 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H68
  have H69 := h ((0 : Int), (2 : Int)) ((0 : Int), (1 : Int)) ((1 : Int), (0 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C69 : (!(c ((0 : Int), (1 : Int)) && c ((0 : Int), (2 : Int)) && c ((1 : Int), (0 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H69
  have H70 := h ((0 : Int), (1 : Int)) ((1 : Int), (0 : Int)) ((1 : Int), (-1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C70 : (!(c ((0 : Int), (1 : Int)) && c ((1 : Int), (-1 : Int)) && c ((1 : Int), (0 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H70
  have H71 := h ((0 : Int), (1 : Int)) ((1 : Int), (0 : Int)) ((2 : Int), (-1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C71 : (!(c ((0 : Int), (1 : Int)) && c ((1 : Int), (0 : Int)) && c ((2 : Int), (-1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H71
  have H72 := h ((0 : Int), (1 : Int)) ((1 : Int), (0 : Int)) ((2 : Int), (0 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C72 : (!(c ((0 : Int), (1 : Int)) && c ((1 : Int), (0 : Int)) && c ((2 : Int), (0 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H72
  have H73 := h ((0 : Int), (1 : Int)) ((1 : Int), (1 : Int)) ((2 : Int), (0 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C73 : (!(c ((0 : Int), (1 : Int)) && c ((1 : Int), (1 : Int)) && c ((2 : Int), (0 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H73
  have H74 := h ((0 : Int), (2 : Int)) ((1 : Int), (1 : Int)) ((1 : Int), (0 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C74 : (!(c ((0 : Int), (2 : Int)) && c ((1 : Int), (0 : Int)) && c ((1 : Int), (1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H74
  have H75 := h ((0 : Int), (2 : Int)) ((1 : Int), (1 : Int)) ((2 : Int), (0 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C75 : (!(c ((0 : Int), (2 : Int)) && c ((1 : Int), (1 : Int)) && c ((2 : Int), (0 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H75
  have H76 := h ((1 : Int), (-2 : Int)) ((1 : Int), (-1 : Int)) ((1 : Int), (0 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C76 : (!(c ((1 : Int), (-2 : Int)) && c ((1 : Int), (-1 : Int)) && c ((1 : Int), (0 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H76
  have H77 := h ((1 : Int), (-2 : Int)) ((1 : Int), (-1 : Int)) ((2 : Int), (-1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C77 : (!(c ((1 : Int), (-2 : Int)) && c ((1 : Int), (-1 : Int)) && c ((2 : Int), (-1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H77
  have H78 := h ((1 : Int), (-2 : Int)) ((2 : Int), (-2 : Int)) ((2 : Int), (-1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C78 : (!(c ((1 : Int), (-2 : Int)) && c ((2 : Int), (-2 : Int)) && c ((2 : Int), (-1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H78
  have H79 := h ((1 : Int), (-1 : Int)) ((1 : Int), (0 : Int)) ((1 : Int), (1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C79 : (!(c ((1 : Int), (-1 : Int)) && c ((1 : Int), (0 : Int)) && c ((1 : Int), (1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H79
  have H80 := h ((1 : Int), (0 : Int)) ((1 : Int), (-1 : Int)) ((2 : Int), (-2 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C80 : (!(c ((1 : Int), (-1 : Int)) && c ((1 : Int), (0 : Int)) && c ((2 : Int), (-2 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H80
  have H81 := h ((1 : Int), (-1 : Int)) ((1 : Int), (0 : Int)) ((2 : Int), (0 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C81 : (!(c ((1 : Int), (-1 : Int)) && c ((1 : Int), (0 : Int)) && c ((2 : Int), (0 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H81
  have H82 := h ((1 : Int), (-1 : Int)) ((2 : Int), (-1 : Int)) ((2 : Int), (0 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C82 : (!(c ((1 : Int), (-1 : Int)) && c ((2 : Int), (-1 : Int)) && c ((2 : Int), (0 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H82
  have H83 := h ((1 : Int), (1 : Int)) ((1 : Int), (0 : Int)) ((2 : Int), (-1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C83 : (!(c ((1 : Int), (0 : Int)) && c ((1 : Int), (1 : Int)) && c ((2 : Int), (-1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H83
  have H84 := h ((1 : Int), (0 : Int)) ((2 : Int), (-1 : Int)) ((2 : Int), (-2 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C84 : (!(c ((1 : Int), (0 : Int)) && c ((2 : Int), (-2 : Int)) && c ((2 : Int), (-1 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H84
  have H85 := h ((1 : Int), (1 : Int)) ((2 : Int), (0 : Int)) ((2 : Int), (-1 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C85 : (!(c ((1 : Int), (1 : Int)) && c ((2 : Int), (-1 : Int)) && c ((2 : Int), (0 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H85
  have H86 := h ((2 : Int), (-2 : Int)) ((2 : Int), (-1 : Int)) ((2 : Int), (0 : Int)) (by decide) (by decide) (by decide) (by decide)
  have C86 : (!(c ((2 : Int), (-2 : Int)) && c ((2 : Int), (-1 : Int)) && c ((2 : Int), (0 : Int)))) = true := by simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H86
  simp only [valid, mask, BitVec.getLsb_ofBoolListLE, List.getD_cons_zero, List.getD_cons_succ, C0, C1, C2, C3, C4, C5, C6, C7, C8, C9, C10, C11, C12, C13, C14, C15, C16, C17, C18, C19, C20, C21, C22, C23, C24, C25, C26, C27, C28, C29, C30, C31, C32, C33, C34, C35, C36, C37, C38, C39, C40, C41, C42, C43, C44, C45, C46, C47, C48, C49, C50, C51, C52, C53, C54, C55, C56, C57, C58, C59, C60, C61, C62, C63, C64, C65, C66, C67, C68, C69, C70, C71, C72, C73, C74, C75, C76, C77, C78, C79, C80, C81, C82, C83, C84, C85, C86, Bool.true_and]

def shift (c : Point → Bool) (d : Point) : Point → Bool := fun p => c (p.1 + d.1, p.2 + d.2)
theorem move0 (c : Point → Bool) : in0 (mask c) = out3 (mask (shift c ((1 : Int), (0 : Int)))) := by
  simp only [in0, out3, mask, BitVec.getLsb_ofBoolListLE, List.getD_cons_zero, List.getD_cons_succ, shift]
  rfl
theorem move1 (c : Point → Bool) : in1 (mask c) = out4 (mask (shift c ((0 : Int), (1 : Int)))) := by
  simp only [in1, out4, mask, BitVec.getLsb_ofBoolListLE, List.getD_cons_zero, List.getD_cons_succ, shift]
  rfl
theorem move2 (c : Point → Bool) : in2 (mask c) = out5 (mask (shift c ((-1 : Int), (1 : Int)))) := by
  simp only [in2, out5, mask, BitVec.getLsb_ofBoolListLE, List.getD_cons_zero, List.getD_cons_succ, shift]
  rfl
theorem move3 (c : Point → Bool) : in3 (mask c) = out0 (mask (shift c ((-1 : Int), (0 : Int)))) := by
  simp only [in3, out0, mask, BitVec.getLsb_ofBoolListLE, List.getD_cons_zero, List.getD_cons_succ, shift]
  rfl
theorem move4 (c : Point → Bool) : in4 (mask c) = out1 (mask (shift c ((0 : Int), (-1 : Int)))) := by
  simp only [in4, out1, mask, BitVec.getLsb_ofBoolListLE, List.getD_cons_zero, List.getD_cons_succ, shift]
  rfl
theorem move5 (c : Point → Bool) : in5 (mask c) = out2 (mask (shift c ((1 : Int), (-1 : Int)))) := by
  simp only [in5, out2, mask, BitVec.getLsb_ofBoolListLE, List.getD_cons_zero, List.getD_cons_succ, shift]
  rfl

def total {α : Type} (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

theorem total_add {α : Type} (xs : List α) (f g : α → Nat) :
    total xs (fun a => f a + g a) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total] at *; omega

theorem total_const {α : Type} (xs : List α) (n : Nat) :
    total xs (fun _ => n) = n * xs.length := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total] at *; rw [Nat.mul_succ]; omega

theorem total_mono {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ a ∈ xs, f a ≤ g a) : total xs f ≤ total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp [total] at *
    omega

theorem total_move {α : Type} (xs : List α) (m : α → α) (f : α → Nat)
    (h : (xs.map m).Perm xs) : total xs (fun a => f (m a)) = total xs f := by
  unfold total
  change (xs.map (f ∘ m)).sum = (xs.map f).sum
  rw [← List.map_map]
  have sum_perm : ∀ {l r : List Nat}, l.Perm r → l.sum = r.sum := by
    intro l r hp
    induction hp <;> simp_all [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  exact sum_perm (h.map f)

/-- A finite periodic lattice is represented by a complete list of quotient sites
and six translations permuting that list.  Colors are lifted to the entire
integer lattice, so this includes arbitrary period lattices (even short ones). -/
theorem periodic_upper {α : Type} (xs : List α) (atSite : α → Point → Bool)
    (moves : Fin 6 → α → α)
    (hc : ∀ a, clusterColor (atSite a))
    (hm : ∀ k, (xs.map (moves k)).Perm xs)
    (hs0 : ∀ a, atSite (moves 0 a) = shift (atSite a) ((1 : Int), (0 : Int)))
    (hs1 : ∀ a, atSite (moves 1 a) = shift (atSite a) ((0 : Int), (1 : Int)))
    (hs2 : ∀ a, atSite (moves 2 a) = shift (atSite a) ((-1 : Int), (1 : Int)))
    (hs3 : ∀ a, atSite (moves 3 a) = shift (atSite a) ((-1 : Int), (0 : Int)))
    (hs4 : ∀ a, atSite (moves 4 a) = shift (atSite a) ((0 : Int), (-1 : Int)))
    (hs5 : ∀ a, atSite (moves 5 a) = shift (atSite a) ((1 : Int), (-1 : Int)))
    : total xs (fun a => (centerDemand (mask (atSite a))).toNat) ≤ 24 * xs.length := by
  have H := total_mono xs (fun a => (centerDemand (mask (atSite a))).toNat + (in0 (mask (atSite a))).toNat + (in1 (mask (atSite a))).toNat + (in2 (mask (atSite a))).toNat + (in3 (mask (atSite a))).toNat + (in4 (mask (atSite a))).toNat + (in5 (mask (atSite a))).toNat) (fun a => 24 + (out0 (mask (atSite a))).toNat + (out1 (mask (atSite a))).toNat + (out2 (mask (atSite a))).toNat + (out3 (mask (atSite a))).toNat + (out4 (mask (atSite a))).toNat + (out5 (mask (atSite a))).toNat) (fun a _ => local_nat _ (mask_valid _ (hc a)))
  simp only [total_add, total_const] at H
  have E0 : total xs (fun a => (in0 (mask (atSite a))).toNat) = total xs (fun a => (out3 (mask (atSite a))).toNat) := by
    simp only [move0, ← hs0]
    exact total_move xs (moves 0) (fun a => (out3 (mask (atSite a))).toNat) (hm 0)
  have E1 : total xs (fun a => (in1 (mask (atSite a))).toNat) = total xs (fun a => (out4 (mask (atSite a))).toNat) := by
    simp only [move1, ← hs1]
    exact total_move xs (moves 1) (fun a => (out4 (mask (atSite a))).toNat) (hm 1)
  have E2 : total xs (fun a => (in2 (mask (atSite a))).toNat) = total xs (fun a => (out5 (mask (atSite a))).toNat) := by
    simp only [move2, ← hs2]
    exact total_move xs (moves 2) (fun a => (out5 (mask (atSite a))).toNat) (hm 2)
  have E3 : total xs (fun a => (in3 (mask (atSite a))).toNat) = total xs (fun a => (out0 (mask (atSite a))).toNat) := by
    simp only [move3, ← hs3]
    exact total_move xs (moves 3) (fun a => (out0 (mask (atSite a))).toNat) (hm 3)
  have E4 : total xs (fun a => (in4 (mask (atSite a))).toNat) = total xs (fun a => (out1 (mask (atSite a))).toNat) := by
    simp only [move4, ← hs4]
    exact total_move xs (moves 4) (fun a => (out1 (mask (atSite a))).toNat) (hm 4)
  have E5 : total xs (fun a => (in5 (mask (atSite a))).toNat) = total xs (fun a => (out2 (mask (atSite a))).toNat) := by
    simp only [move5, ← hs5]
    exact total_move xs (moves 5) (fun a => (out2 (mask (atSite a))).toNat) (hm 5)
  omega

theorem demand_selected (x : BitVec 19) :
    (if x.getLsbD 9 then (54 : BitVec 8) else 0) ≤ centerDemand x := by
  unfold centerDemand demand
  bv_decide

theorem center_selected (c : Point → Bool) :
    54 * (if c ((0 : Int), (0 : Int)) then 1 else 0) ≤ (centerDemand (mask c)).toNat := by
  have h := demand_selected (mask c)
  change (BitVec.toNat (if (mask c).getLsbD 9 then (54 : BitVec 8) else 0)) ≤ _ at h
  simp only [mask, BitVec.getLsb_ofBoolListLE, List.getD_cons_succ, List.getD_cons_zero] at h
  cases hs : c ((0 : Int), (0 : Int)) <;> simp [hs] at h ⊢ <;> exact h

theorem total_mul {α : Type} (xs : List α) (n : Nat) (f : α → Nat) :
    total xs (fun a => n * f a) = n * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp [total, Nat.mul_add] at *; rw [ih]

theorem periodic_density {α : Type} (xs : List α) (atSite : α → Point → Bool)
    (moves : Fin 6 → α → α)
    (hc : ∀ a, clusterColor (atSite a))
    (hm : ∀ k, (xs.map (moves k)).Perm xs)
    (hs0 : ∀ a, atSite (moves 0 a) = shift (atSite a) ((1 : Int), (0 : Int)))
    (hs1 : ∀ a, atSite (moves 1 a) = shift (atSite a) ((0 : Int), (1 : Int)))
    (hs2 : ∀ a, atSite (moves 2 a) = shift (atSite a) ((-1 : Int), (1 : Int)))
    (hs3 : ∀ a, atSite (moves 3 a) = shift (atSite a) ((-1 : Int), (0 : Int)))
    (hs4 : ∀ a, atSite (moves 4 a) = shift (atSite a) ((0 : Int), (-1 : Int)))
    (hs5 : ∀ a, atSite (moves 5 a) = shift (atSite a) ((1 : Int), (-1 : Int)))
    : 9 * total xs (fun a => if atSite a ((0 : Int), (0 : Int)) then 1 else 0) ≤ 4 * xs.length := by
  have h := periodic_upper xs atSite moves hc hm hs0 hs1 hs2 hs3 hs4 hs5
  have H := total_mono xs (fun a => 54 * (if atSite a ((0 : Int), (0 : Int)) then 1 else 0)) (fun a => (centerDemand (mask (atSite a))).toNat) (fun a _ => center_selected (atSite a))
  rw [total_mul] at H
  omega

#print axioms periodic_upper
#print axioms periodic_density
end TriangleCertificate
