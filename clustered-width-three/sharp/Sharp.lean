import Std
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace StackedPump
abbrev Row := Array Int
abbrev Term := Int × Nat × Nat × Nat
def terms : Array (Array Term) := #[#[(-13, 0, 0, 0), (15, 9, 9, 9), (15, 9, 9, 10), (15, 9, 9, 11), (15, 9, 10, 9), (15, 9, 10, 10), (15, 9, 11, 9), (15, 10, 9, 9), (15, 10, 9, 10), (15, 10, 10, 9), (15, 11, 9, 9)],
#[(-13, 0, 1, 1)],
#[(-13, 0, 1, 1), (-13, 0, 1, 2), (-13, 0, 2, 1), (-13, 0, 1, 1), (15, 9, 12, 12)],
#[(-13, 0, 1, 1), (-13, 0, 1, 2), (-13, 0, 1, 3), (-13, 0, 2, 1), (-13, 0, 2, 2), (-13, 0, 3, 1), (-13, 0, 1, 1), (-13, 0, 1, 2), (-13, 0, 2, 1), (-13, 0, 1, 1), (15, 9, 12, 12), (15, 9, 12, 13), (15, 9, 13, 12), (15, 10, 12, 12)],
#[(-13, 1, 0, 4)],
#[(-13, 1, 0, 4), (-13, 1, 0, 5), (-13, 1, 0, 4), (-13, 2, 0, 4), (15, 12, 9, 14)],
#[(-13, 1, 0, 4), (-13, 1, 0, 5), (-13, 1, 0, 6), (-13, 1, 0, 4), (-13, 1, 0, 5), (-13, 1, 0, 4), (-13, 2, 0, 4), (-13, 2, 0, 5), (-13, 2, 0, 4), (-13, 3, 0, 4), (15, 12, 9, 14), (15, 12, 9, 15), (15, 12, 10, 14), (15, 13, 9, 14)],
#[(-13, 1, 1, 7)],
#[(-13, 1, 1, 7), (-13, 1, 1, 8), (-13, 1, 2, 7), (-13, 2, 1, 7), (15, 12, 12, 16)],
#[(-13, 4, 4, 0)],
#[(-13, 4, 4, 0), (-13, 4, 4, 0), (-13, 4, 5, 0), (-13, 5, 4, 0), (15, 14, 14, 9)],
#[(-13, 4, 4, 0), (-13, 4, 4, 0), (-13, 4, 4, 0), (-13, 4, 5, 0), (-13, 4, 5, 0), (-13, 4, 6, 0), (-13, 5, 4, 0), (-13, 5, 4, 0), (-13, 5, 5, 0), (-13, 6, 4, 0), (15, 14, 14, 9), (15, 14, 14, 10), (15, 14, 15, 9), (15, 15, 14, 9)],
#[(-13, 4, 7, 1)],
#[(-13, 4, 7, 1), (-13, 4, 7, 2), (-13, 4, 8, 1), (-13, 5, 7, 1), (15, 14, 16, 12)],
#[(-13, 7, 4, 4)],
#[(-13, 7, 4, 4), (-13, 7, 4, 5), (-13, 7, 5, 4), (-13, 8, 4, 4), (15, 16, 14, 14)],
#[(-13, 7, 7, 7)]]

def evalTerm (a b c : Row) (t : Term) : Int :=
  t.1 + a[t.2.1]! + b[t.2.2.1]! + c[t.2.2.2]!
def merge (a b c : Row) : Row :=
  terms.map (fun ts => ts.foldl (fun x t => max x (evalTerm a b c t)) (evalTerm a b c ts[0]!))
inductive Expr where
  | empty
  | node (a b c : Expr)
def eval : Expr → Row
  | .empty => Array.replicate 17 0
  | .node a b c => merge (eval a) (eval b) (eval c)
def n : Expr → Nat
  | .empty => 0
  | .node a b c => 1+n a+n b+n c
inductive Ctx where
  | hole
  | left (x : Ctx) (b c : Expr)
  | middle (x : Ctx) (a c : Expr)
  | right (x : Ctx) (a b : Expr)
def fill : Ctx → Expr → Expr
  | .hole, e => e
  | .left x b c, e => .node (fill x e) b c
  | .middle x a c, e => .node a (fill x e) c
  | .right x a b, e => .node a b (fill x e)
def extra : Ctx → Nat
  | .hole => 0
  | .left x b c => 1+extra x+n b+n c
  | .middle x a c => 1+n a+extra x+n c
  | .right x a b => 1+n a+n b+extra x
theorem fill_eval {a b : Expr} (h : eval a = eval b) (c : Ctx) :
    eval (fill c a) = eval (fill c b) := by
  induction c <;> simp_all [fill,eval]
theorem fill_n (c : Ctx) (e : Expr) : n (fill c e) = extra c + n e := by
  induction c <;> simp_all [fill,n,extra] <;> omega
def t1 : Expr := Expr.node Expr.empty Expr.empty Expr.empty
def t2 : Expr := Expr.node Expr.empty Expr.empty t1
def t3 : Expr := Expr.node t2 t1 Expr.empty
def t4 : Expr := Expr.node t3 Expr.empty Expr.empty
def t5 : Expr := Expr.node Expr.empty t1 t4
def t6 : Expr := Expr.node Expr.empty Expr.empty t5
def t7 : Expr := Expr.node t6 Expr.empty t1
def t8 : Expr := Expr.node t7 Expr.empty Expr.empty
def t9 : Expr := Expr.node Expr.empty t8 Expr.empty
def t10 : Expr := Expr.node Expr.empty Expr.empty t9
def t11 : Expr := Expr.node t10 Expr.empty t1
def t12 : Expr := Expr.node t1 t11 Expr.empty
def t13 : Expr := Expr.node t12 Expr.empty Expr.empty
def t14 : Expr := Expr.node Expr.empty t13 Expr.empty
def t15 : Expr := Expr.node t14 Expr.empty Expr.empty
def t16 : Expr := Expr.node Expr.empty t15 t1
def t17 : Expr := Expr.node Expr.empty t1 t15
def t18 : Expr := Expr.node t16 t17 Expr.empty
def t19 : Expr := Expr.node t18 Expr.empty Expr.empty
def t20 : Expr := Expr.node Expr.empty t19 Expr.empty
def t21 : Expr := Expr.node t20 Expr.empty Expr.empty
def t22 : Expr := Expr.node Expr.empty t21 t1
def t23 : Expr := Expr.node Expr.empty t1 t21
def t24 : Expr := Expr.node t22 t23 Expr.empty
def t25 : Expr := Expr.node t24 Expr.empty Expr.empty
def t26 : Expr := Expr.node Expr.empty t25 Expr.empty
def t27 : Expr := Expr.node t26 Expr.empty Expr.empty
def t28 : Expr := Expr.node Expr.empty t1 t27
def seed : Expr := t26
def pump : Ctx := (Ctx.middle (Ctx.left (Ctx.left (Ctx.middle (Ctx.left Ctx.hole Expr.empty Expr.empty) Expr.empty t1) t28 Expr.empty) Expr.empty Expr.empty) Expr.empty Expr.empty)

def weights : Array Int := #[-39,-11,-11,-11,-11,-11,-11,17,17,-11,-11,-11,17,17,17,17,45]
def rootScore (a : Row) : Int :=
  (List.range 17).foldl (fun z i => max z (a[i]! + weights[i]!)) (a[0]! - 39)
theorem seed_n : n seed = 103 := by native_decide
theorem pump_extra : extra pump = 112 := by native_decide
theorem pump_fixed : eval (fill pump seed) = eval seed := by native_decide
theorem seed_profile : eval seed = #[33,5,5,33,5,5,33,5,5,-23,5,5,-23,5,-23,5,-23] := by native_decide
theorem base_root : rootScore (eval seed) = 22 := by native_decide
def iter : Nat → Expr
  | 0 => seed
  | r+1 => fill pump (iter r)
theorem iter_eval (r : Nat) : eval (iter r) = eval seed := by
  induction r with
  | zero => rfl
  | succ r ih => exact (fill_eval ih pump).trans pump_fixed
theorem iter_n (r : Nat) : n (iter r) = 103 + 112*r := by
  induction r with
  | zero => exact seed_n
  | succ r ih =>
    rw [iter,fill_n,pump_extra,ih]
    omega
def family (r : Nat) : Expr := iter r
theorem family_n (r : Nat) : n (family r) + 3 = 106+112*r := by
  rw [family,iter_n]
  omega
theorem family_root (r : Nat) : rootScore (eval (family r)) = 22 := by
  rw [family, iter_eval,base_root]
theorem family_arithmetic (r : Nat) : 28*(50+52*r) = 13*(106+112*r)+22 := by omega
#print axioms fill_eval
#print axioms fill_n
#print axioms seed_n
#print axioms pump_extra
#print axioms pump_fixed
#print axioms seed_profile
#print axioms base_root
#print axioms iter_eval
#print axioms iter_n
#print axioms family_n
#print axioms family_root
#print axioms family_arithmetic
end StackedPump
