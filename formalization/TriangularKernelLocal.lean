import Std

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


-- A ten-site pair consists of the central star and three outer sites
-- of the neighbor in its first direction. All verification below uses
-- finite kernel reduction rather than the Lean compiler's SAT checker.
def stamp (b0 b1 b2 b3 b4 b5 b6 : Bool) : BitVec 7 :=
  (if b0 then (1 : BitVec 7) else 0) + (if b1 then (2 : BitVec 7) else 0) + (if b2 then (4 : BitVec 7) else 0) + (if b3 then (8 : BitVec 7) else 0) + (if b4 then (16 : BitVec 7) else 0) + (if b5 then (32 : BitVec 7) else 0) + (if b6 then (64 : BitVec 7) else 0)

def centerOK (b0 b1 b2 b3 b4 b5 b6 : Bool) : Bool :=
  (!(b4 && b3 && b5)) &&
  (!(b4 && b3 && b2)) &&
  (!(b4 && b5 && b6)) &&
  (!(b4 && b0 && b2)) &&
  (!(b4 && b0 && b6)) &&
  (!(b4 && b0 && b1)) &&
  (!(b3 && b5 && b0)) &&
  (!(b3 && b0 && b6)) &&
  (!(b3 && b0 && b1)) &&
  (!(b3 && b2 && b1)) &&
  (!(b5 && b0 && b2)) &&
  (!(b5 && b0 && b1)) &&
  (!(b5 && b6 && b1)) &&
  (!(b0 && b2 && b6)) &&
  (!(b2 && b6 && b1))

def pairOK (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : Bool :=
  (!(b4 && b3 && b5)) &&
  (!(b4 && b3 && b2)) &&
  (!(b4 && b5 && b6)) &&
  (!(b4 && b0 && b2)) &&
  (!(b4 && b0 && b6)) &&
  (!(b4 && b0 && b1)) &&
  (!(b3 && b5 && b0)) &&
  (!(b3 && b0 && b6)) &&
  (!(b3 && b0 && b1)) &&
  (!(b3 && b2 && b1)) &&
  (!(b3 && b2 && b9)) &&
  (!(b5 && b0 && b2)) &&
  (!(b5 && b0 && b1)) &&
  (!(b5 && b6 && b1)) &&
  (!(b5 && b6 && b7)) &&
  (!(b0 && b2 && b6)) &&
  (!(b0 && b2 && b9)) &&
  (!(b0 && b6 && b7)) &&
  (!(b0 && b1 && b9)) &&
  (!(b0 && b1 && b7)) &&
  (!(b0 && b1 && b8)) &&
  (!(b2 && b6 && b1)) &&
  (!(b2 && b1 && b7)) &&
  (!(b2 && b1 && b8)) &&
  (!(b2 && b9 && b8)) &&
  (!(b6 && b1 && b9)) &&
  (!(b6 && b1 && b8)) &&
  (!(b6 && b7 && b8)) &&
  (!(b1 && b9 && b7)) &&
  (!(b9 && b7 && b8))

def maxIn (p : BitVec 7) : Nat :=
  if [2,10,18,26,34,42,50].contains p then 12 else
  if [6,22,38,54,66,74,82,90].contains p then 9 else 3

theorem pair_bound : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool),
    pairOK b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 = true →
    (weight (stamp b1 b0 b6 b7 b8 b9 b2)).toNat ≤ maxIn (stamp b0 b1 b2 b3 b4 b5 b6) := by decide

theorem center_bound : ∀ (b0 b1 b2 b3 b4 b5 b6 : Bool),
    centerOK b0 b1 b2 b3 b4 b5 b6 = true →
    stamp b0 b1 b2 b3 b4 b5 b6 ≠ 42 →
    stamp b0 b1 b2 b3 b4 b5 b6 ≠ 84 →
    (demand (stamp b0 b1 b2 b3 b4 b5 b6)).toNat + maxIn (stamp b0 b1 b2 b3 b4 b5 b6) + maxIn (stamp b0 b2 b3 b4 b5 b6 b1) + maxIn (stamp b0 b3 b4 b5 b6 b1 b2) + maxIn (stamp b0 b4 b5 b6 b1 b2 b3) + maxIn (stamp b0 b5 b6 b1 b2 b3 b4) + maxIn (stamp b0 b6 b1 b2 b3 b4 b5) ≤
    24 + (weight (stamp b0 b1 b2 b3 b4 b5 b6)).toNat + (weight (stamp b0 b2 b3 b4 b5 b6 b1)).toNat + (weight (stamp b0 b3 b4 b5 b6 b1 b2)).toNat + (weight (stamp b0 b4 b5 b6 b1 b2 b3)).toNat + (weight (stamp b0 b5 b6 b1 b2 b3 b4)).toNat + (weight (stamp b0 b6 b1 b2 b3 b4 b5)).toNat := by decide

theorem stamp42 : ∀ (b0 b1 b2 b3 b4 b5 b6 : Bool), stamp b0 b1 b2 b3 b4 b5 b6 = 42 →
    b0 = false ∧ b1 = true ∧ b2 = false ∧ b3 = true ∧ b4 = false ∧ b5 = true ∧ b6 = false := by
  intro b0 b1 b2 b3 b4 b5 b6
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide

theorem stamp84 : ∀ (b0 b1 b2 b3 b4 b5 b6 : Bool), stamp b0 b1 b2 b3 b4 b5 b6 = 84 →
    b0 = false ∧ b1 = false ∧ b2 = true ∧ b3 = false ∧ b4 = true ∧ b5 = false ∧ b6 = true := by
  intro b0 b1 b2 b3 b4 b5 b6
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide

def selectedIn (u v w : Bool) := (weight (stamp true false false u v w false)).toNat
def emptyIn (u v w : Bool) := (weight (stamp false false true u v w true)).toNat

theorem selected_in_bound : ∀ (u v w : Bool), selectedIn u v w ≤ 12 ∧
    (u = w → selectedIn u v w ≤ 9) := by decide

theorem empty_in_bound : ∀ (u v w : Bool),
    pairOK false false true false true false true u v w = true →
    emptyIn u v w ≤ 3 ∧ (u ≠ w → emptyIn u v w = 0) := by decide

theorem parity_corner : ∀ (c0 c1 c2 c3 c4 c5 : Bool),
    c0 = c1 ∨ c2 = c3 ∨ c4 = c5 ∨ c1 ≠ c2 ∨ c3 ≠ c4 ∨ c5 ≠ c0 := by decide

theorem alternating_bound (c0 c1 c2 c3 c4 c5 m0 m1 m2 m3 m4 m5 : Bool)
    (e1 : pairOK false false true false true false true c1 m1 c2 = true)
    (e3 : pairOK false false true false true false true c3 m3 c4 = true)
    (e5 : pairOK false false true false true false true c5 m5 c0 = true) :
    selectedIn c0 m0 c1 + emptyIn c1 m1 c2 +
    selectedIn c2 m2 c3 + emptyIn c3 m3 c4 +
    selectedIn c4 m4 c5 + emptyIn c5 m5 c0 ≤ 42 := by
  obtain ⟨s0, s0'⟩ := selected_in_bound c0 m0 c1
  obtain ⟨s2, s2'⟩ := selected_in_bound c2 m2 c3
  obtain ⟨s4, s4'⟩ := selected_in_bound c4 m4 c5
  obtain ⟨u1, u1'⟩ := empty_in_bound c1 m1 c2 e1
  obtain ⟨u3, u3'⟩ := empty_in_bound c3 m3 c4 e3
  obtain ⟨u5, u5'⟩ := empty_in_bound c5 m5 c0 e5
  rcases parity_corner c0 c1 c2 c3 c4 c5 with h | h | h | h | h | h
  · have := s0' h; omega
  · have := s2' h; omega
  · have := s4' h; omega
  · have := u1' h; omega
  · have := u3' h; omega
  · have := u5' h; omega

#print axioms pair_bound
#print axioms center_bound
#print axioms alternating_bound

theorem local_nat_kernel (x : BitVec 19) (h : valid x = true) :
    (centerDemand x).toNat + (in0 x).toNat + (in1 x).toNat + (in2 x).toNat + (in3 x).toNat + (in4 x).toNat + (in5 x).toNat ≤
    24 + (out0 x).toNat + (out1 x).toNat + (out2 x).toNat + (out3 x).toNat + (out4 x).toNat + (out5 x).toNat := by
  simp only [valid, Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨H0, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, H16, H17, H18, H19, H20, H21, H22, H23, H24, H25, H26, H27, H28, H29, H30, H31, H32, H33, H34, H35, H36, H37, H38, H39, H40, H41, H42, H43, H44, H45, H46, H47, H48, H49, H50, H51, H52, H53, H54, H55, H56, H57, H58, H59, H60, H61, H62, H63, H64, H65, H66, H67, H68, H69, H70, H71, H72, H73, H74, H75, H76, H77, H78, H79, H80, H81, H82, H83, H84, H85, H86⟩
  have VC : centerOK (x.getLsbD 9) (x.getLsbD 14) (x.getLsbD 10) (x.getLsbD 5) (x.getLsbD 4) (x.getLsbD 8) (x.getLsbD 13) = true := by
    simp only [centerOK, Bool.and_eq_true, and_assoc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H29
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H30
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H33
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H34
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H35
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H36
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H39
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H40
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H41
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H43
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H53
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H55
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H57
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H61
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H70
  have V0 : pairOK (x.getLsbD 9) (x.getLsbD 14) (x.getLsbD 10) (x.getLsbD 5) (x.getLsbD 4) (x.getLsbD 8) (x.getLsbD 13) (x.getLsbD 17) (x.getLsbD 18) (x.getLsbD 15) = true := by
    simp only [pairOK, Bool.and_eq_true, and_assoc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H29
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H30
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H33
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H34
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H35
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H36
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H39
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H40
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H41
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H43
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H44
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H53
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H55
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H57
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H59
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H61
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H62
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H65
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H66
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H67
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H68
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H70
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H71
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H72
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H73
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H79
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H81
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H82
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H83
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H85
  have V1 : pairOK (x.getLsbD 9) (x.getLsbD 10) (x.getLsbD 5) (x.getLsbD 4) (x.getLsbD 8) (x.getLsbD 13) (x.getLsbD 14) (x.getLsbD 15) (x.getLsbD 11) (x.getLsbD 6) = true := by
    simp only [pairOK, Bool.and_eq_true, and_assoc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H33
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H29
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H57
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H39
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H55
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H53
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H35
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H36
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H34
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H30
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H28
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H40
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H61
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H70
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H79
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H41
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H37
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H66
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H45
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H62
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H60
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H43
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H44
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H42
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H38
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H46
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H69
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H74
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H47
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H48
  have V2 : pairOK (x.getLsbD 9) (x.getLsbD 5) (x.getLsbD 4) (x.getLsbD 8) (x.getLsbD 13) (x.getLsbD 14) (x.getLsbD 10) (x.getLsbD 6) (x.getLsbD 2) (x.getLsbD 1) = true := by
    simp only [pairOK, Bool.and_eq_true, and_assoc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H57
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H33
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H70
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H35
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H61
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H40
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H55
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H53
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H39
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H29
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H11
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H36
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H41
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H43
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H46
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H34
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H12
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H45
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H14
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H37
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H17
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H30
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H28
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H16
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H8
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H15
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H18
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H19
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H13
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H9
  have V3 : pairOK (x.getLsbD 9) (x.getLsbD 4) (x.getLsbD 8) (x.getLsbD 13) (x.getLsbD 14) (x.getLsbD 10) (x.getLsbD 5) (x.getLsbD 1) (x.getLsbD 0) (x.getLsbD 3) = true := by
    simp only [pairOK, Bool.and_eq_true, and_assoc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H70
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H57
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H43
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H55
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H41
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H36
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H61
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H40
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H35
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H33
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H27
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H53
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H34
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H30
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H15
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H39
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H25
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H14
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H23
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H12
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H7
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H29
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H11
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H6
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H4
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H21
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H5
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H2
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H10
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H1
  have V4 : pairOK (x.getLsbD 9) (x.getLsbD 8) (x.getLsbD 13) (x.getLsbD 14) (x.getLsbD 10) (x.getLsbD 5) (x.getLsbD 4) (x.getLsbD 3) (x.getLsbD 7) (x.getLsbD 12) = true := by
    simp only [pairOK, Bool.and_eq_true, and_assoc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H43
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H70
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H30
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H61
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H34
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H53
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H41
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H36
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H55
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H57
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H76
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H40
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H39
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H29
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H21
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H35
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H63
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H23
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H54
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H25
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H49
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H33
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H27
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H50
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H51
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H32
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H31
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H22
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H26
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H24
  have V5 : pairOK (x.getLsbD 9) (x.getLsbD 13) (x.getLsbD 14) (x.getLsbD 10) (x.getLsbD 5) (x.getLsbD 4) (x.getLsbD 8) (x.getLsbD 12) (x.getLsbD 16) (x.getLsbD 17) = true := by
    simp only [pairOK, Bool.and_eq_true, and_assoc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H30
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H43
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H29
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H41
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H39
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H40
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H34
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H53
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H61
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H70
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H71
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H36
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H35
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H33
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H32
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H55
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H67
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H54
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H65
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H63
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H64
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H57
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H76
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H80
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H84
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H59
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H58
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H56
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H77
    · simpa only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using H78
  by_cases h42 : stamp (x.getLsbD 9) (x.getLsbD 14) (x.getLsbD 10) (x.getLsbD 5) (x.getLsbD 4) (x.getLsbD 8) (x.getLsbD 13) = 42
  · obtain ⟨E0, E1, E2, E3, E4, E5, E6⟩ := stamp42 (x.getLsbD 9) (x.getLsbD 14) (x.getLsbD 10) (x.getLsbD 5) (x.getLsbD 4) (x.getLsbD 8) (x.getLsbD 13) h42
    have EV1 : pairOK false false true false true false true (x.getLsbD 15) (x.getLsbD 11) (x.getLsbD 6) = true := by simpa only [E0, E1, E2, E3, E4, E5, E6] using V1
    have EV3 : pairOK false false true false true false true (x.getLsbD 1) (x.getLsbD 0) (x.getLsbD 3) = true := by simpa only [E0, E1, E2, E3, E4, E5, E6] using V3
    have EV5 : pairOK false false true false true false true (x.getLsbD 12) (x.getLsbD 16) (x.getLsbD 17) = true := by simpa only [E0, E1, E2, E3, E4, E5, E6] using V5
    have HH := alternating_bound (x.getLsbD 17) (x.getLsbD 15) (x.getLsbD 6) (x.getLsbD 1) (x.getLsbD 3) (x.getLsbD 12) (x.getLsbD 18) (x.getLsbD 11) (x.getLsbD 2) (x.getLsbD 0) (x.getLsbD 7) (x.getLsbD 16) EV1 EV3 EV5
    have IW0 : (in0 x).toNat = selectedIn (x.getLsbD 17) (x.getLsbD 18) (x.getLsbD 15) := by simp only [in0, selectedIn, stamp, E0, E1, E2, E3, E4, E5, E6]
    have IW1 : (in1 x).toNat = emptyIn (x.getLsbD 15) (x.getLsbD 11) (x.getLsbD 6) := by simp only [in1, emptyIn, stamp, E0, E1, E2, E3, E4, E5, E6]
    have IW2 : (in2 x).toNat = selectedIn (x.getLsbD 6) (x.getLsbD 2) (x.getLsbD 1) := by simp only [in2, selectedIn, stamp, E0, E1, E2, E3, E4, E5, E6]
    have IW3 : (in3 x).toNat = emptyIn (x.getLsbD 1) (x.getLsbD 0) (x.getLsbD 3) := by simp only [in3, emptyIn, stamp, E0, E1, E2, E3, E4, E5, E6]
    have IW4 : (in4 x).toNat = selectedIn (x.getLsbD 3) (x.getLsbD 7) (x.getLsbD 12) := by simp only [in4, selectedIn, stamp, E0, E1, E2, E3, E4, E5, E6]
    have IW5 : (in5 x).toNat = emptyIn (x.getLsbD 12) (x.getLsbD 16) (x.getLsbD 17) := by simp only [in5, emptyIn, stamp, E0, E1, E2, E3, E4, E5, E6]
    have D0 : (centerDemand x).toNat = 0 := by rw [centerDemand, E0, E1, E2, E3, E4, E5, E6]; decide
    have OW0 : (out0 x).toNat = 3 := by rw [out0, E0, E1, E2, E3, E4, E5, E6]; decide
    have OW1 : (out1 x).toNat = 3 := by rw [out1, E0, E1, E2, E3, E4, E5, E6]; decide
    have OW2 : (out2 x).toNat = 3 := by rw [out2, E0, E1, E2, E3, E4, E5, E6]; decide
    have OW3 : (out3 x).toNat = 3 := by rw [out3, E0, E1, E2, E3, E4, E5, E6]; decide
    have OW4 : (out4 x).toNat = 3 := by rw [out4, E0, E1, E2, E3, E4, E5, E6]; decide
    have OW5 : (out5 x).toNat = 3 := by rw [out5, E0, E1, E2, E3, E4, E5, E6]; decide
    omega
  by_cases h84 : stamp (x.getLsbD 9) (x.getLsbD 14) (x.getLsbD 10) (x.getLsbD 5) (x.getLsbD 4) (x.getLsbD 8) (x.getLsbD 13) = 84
  · obtain ⟨E0, E1, E2, E3, E4, E5, E6⟩ := stamp84 (x.getLsbD 9) (x.getLsbD 14) (x.getLsbD 10) (x.getLsbD 5) (x.getLsbD 4) (x.getLsbD 8) (x.getLsbD 13) h84
    have EV2 : pairOK false false true false true false true (x.getLsbD 6) (x.getLsbD 2) (x.getLsbD 1) = true := by simpa only [E0, E1, E2, E3, E4, E5, E6] using V2
    have EV4 : pairOK false false true false true false true (x.getLsbD 3) (x.getLsbD 7) (x.getLsbD 12) = true := by simpa only [E0, E1, E2, E3, E4, E5, E6] using V4
    have EV0 : pairOK false false true false true false true (x.getLsbD 17) (x.getLsbD 18) (x.getLsbD 15) = true := by simpa only [E0, E1, E2, E3, E4, E5, E6] using V0
    have HH := alternating_bound (x.getLsbD 15) (x.getLsbD 6) (x.getLsbD 1) (x.getLsbD 3) (x.getLsbD 12) (x.getLsbD 17) (x.getLsbD 11) (x.getLsbD 2) (x.getLsbD 0) (x.getLsbD 7) (x.getLsbD 16) (x.getLsbD 18) EV2 EV4 EV0
    have IW1 : (in1 x).toNat = selectedIn (x.getLsbD 15) (x.getLsbD 11) (x.getLsbD 6) := by simp only [in1, selectedIn, stamp, E0, E1, E2, E3, E4, E5, E6]
    have IW2 : (in2 x).toNat = emptyIn (x.getLsbD 6) (x.getLsbD 2) (x.getLsbD 1) := by simp only [in2, emptyIn, stamp, E0, E1, E2, E3, E4, E5, E6]
    have IW3 : (in3 x).toNat = selectedIn (x.getLsbD 1) (x.getLsbD 0) (x.getLsbD 3) := by simp only [in3, selectedIn, stamp, E0, E1, E2, E3, E4, E5, E6]
    have IW4 : (in4 x).toNat = emptyIn (x.getLsbD 3) (x.getLsbD 7) (x.getLsbD 12) := by simp only [in4, emptyIn, stamp, E0, E1, E2, E3, E4, E5, E6]
    have IW5 : (in5 x).toNat = selectedIn (x.getLsbD 12) (x.getLsbD 16) (x.getLsbD 17) := by simp only [in5, selectedIn, stamp, E0, E1, E2, E3, E4, E5, E6]
    have IW0 : (in0 x).toNat = emptyIn (x.getLsbD 17) (x.getLsbD 18) (x.getLsbD 15) := by simp only [in0, emptyIn, stamp, E0, E1, E2, E3, E4, E5, E6]
    have D0 : (centerDemand x).toNat = 0 := by rw [centerDemand, E0, E1, E2, E3, E4, E5, E6]; decide
    have OW0 : (out0 x).toNat = 3 := by rw [out0, E0, E1, E2, E3, E4, E5, E6]; decide
    have OW1 : (out1 x).toNat = 3 := by rw [out1, E0, E1, E2, E3, E4, E5, E6]; decide
    have OW2 : (out2 x).toNat = 3 := by rw [out2, E0, E1, E2, E3, E4, E5, E6]; decide
    have OW3 : (out3 x).toNat = 3 := by rw [out3, E0, E1, E2, E3, E4, E5, E6]; decide
    have OW4 : (out4 x).toNat = 3 := by rw [out4, E0, E1, E2, E3, E4, E5, E6]; decide
    have OW5 : (out5 x).toNat = 3 := by rw [out5, E0, E1, E2, E3, E4, E5, E6]; decide
    omega
  have HC := center_bound (x.getLsbD 9) (x.getLsbD 14) (x.getLsbD 10) (x.getLsbD 5) (x.getLsbD 4) (x.getLsbD 8) (x.getLsbD 13) VC h42 h84
  change (centerDemand x).toNat + maxIn (stamp (x.getLsbD 9) (x.getLsbD 14) (x.getLsbD 10) (x.getLsbD 5) (x.getLsbD 4) (x.getLsbD 8) (x.getLsbD 13)) + maxIn (stamp (x.getLsbD 9) (x.getLsbD 10) (x.getLsbD 5) (x.getLsbD 4) (x.getLsbD 8) (x.getLsbD 13) (x.getLsbD 14)) + maxIn (stamp (x.getLsbD 9) (x.getLsbD 5) (x.getLsbD 4) (x.getLsbD 8) (x.getLsbD 13) (x.getLsbD 14) (x.getLsbD 10)) + maxIn (stamp (x.getLsbD 9) (x.getLsbD 4) (x.getLsbD 8) (x.getLsbD 13) (x.getLsbD 14) (x.getLsbD 10) (x.getLsbD 5)) + maxIn (stamp (x.getLsbD 9) (x.getLsbD 8) (x.getLsbD 13) (x.getLsbD 14) (x.getLsbD 10) (x.getLsbD 5) (x.getLsbD 4)) + maxIn (stamp (x.getLsbD 9) (x.getLsbD 13) (x.getLsbD 14) (x.getLsbD 10) (x.getLsbD 5) (x.getLsbD 4) (x.getLsbD 8)) ≤ 24 + (out0 x).toNat + (out1 x).toNat + (out2 x).toNat + (out3 x).toNat + (out4 x).toNat + (out5 x).toNat at HC
  have IB0 := pair_bound (x.getLsbD 9) (x.getLsbD 14) (x.getLsbD 10) (x.getLsbD 5) (x.getLsbD 4) (x.getLsbD 8) (x.getLsbD 13) (x.getLsbD 17) (x.getLsbD 18) (x.getLsbD 15) V0
  change (in0 x).toNat ≤ maxIn (stamp (x.getLsbD 9) (x.getLsbD 14) (x.getLsbD 10) (x.getLsbD 5) (x.getLsbD 4) (x.getLsbD 8) (x.getLsbD 13)) at IB0
  have IB1 := pair_bound (x.getLsbD 9) (x.getLsbD 10) (x.getLsbD 5) (x.getLsbD 4) (x.getLsbD 8) (x.getLsbD 13) (x.getLsbD 14) (x.getLsbD 15) (x.getLsbD 11) (x.getLsbD 6) V1
  change (in1 x).toNat ≤ maxIn (stamp (x.getLsbD 9) (x.getLsbD 10) (x.getLsbD 5) (x.getLsbD 4) (x.getLsbD 8) (x.getLsbD 13) (x.getLsbD 14)) at IB1
  have IB2 := pair_bound (x.getLsbD 9) (x.getLsbD 5) (x.getLsbD 4) (x.getLsbD 8) (x.getLsbD 13) (x.getLsbD 14) (x.getLsbD 10) (x.getLsbD 6) (x.getLsbD 2) (x.getLsbD 1) V2
  change (in2 x).toNat ≤ maxIn (stamp (x.getLsbD 9) (x.getLsbD 5) (x.getLsbD 4) (x.getLsbD 8) (x.getLsbD 13) (x.getLsbD 14) (x.getLsbD 10)) at IB2
  have IB3 := pair_bound (x.getLsbD 9) (x.getLsbD 4) (x.getLsbD 8) (x.getLsbD 13) (x.getLsbD 14) (x.getLsbD 10) (x.getLsbD 5) (x.getLsbD 1) (x.getLsbD 0) (x.getLsbD 3) V3
  change (in3 x).toNat ≤ maxIn (stamp (x.getLsbD 9) (x.getLsbD 4) (x.getLsbD 8) (x.getLsbD 13) (x.getLsbD 14) (x.getLsbD 10) (x.getLsbD 5)) at IB3
  have IB4 := pair_bound (x.getLsbD 9) (x.getLsbD 8) (x.getLsbD 13) (x.getLsbD 14) (x.getLsbD 10) (x.getLsbD 5) (x.getLsbD 4) (x.getLsbD 3) (x.getLsbD 7) (x.getLsbD 12) V4
  change (in4 x).toNat ≤ maxIn (stamp (x.getLsbD 9) (x.getLsbD 8) (x.getLsbD 13) (x.getLsbD 14) (x.getLsbD 10) (x.getLsbD 5) (x.getLsbD 4)) at IB4
  have IB5 := pair_bound (x.getLsbD 9) (x.getLsbD 13) (x.getLsbD 14) (x.getLsbD 10) (x.getLsbD 5) (x.getLsbD 4) (x.getLsbD 8) (x.getLsbD 12) (x.getLsbD 16) (x.getLsbD 17) V5
  change (in5 x).toNat ≤ maxIn (stamp (x.getLsbD 9) (x.getLsbD 13) (x.getLsbD 14) (x.getLsbD 10) (x.getLsbD 5) (x.getLsbD 4) (x.getLsbD 8)) at IB5
  omega

#print axioms local_nat_kernel
end TriangleCertificate

