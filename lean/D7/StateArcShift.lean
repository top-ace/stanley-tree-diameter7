import D7.StateArcCross

/-!
# Positive branch on a two-parameter curve

Use the same cubic terminal curve at both parameters. Moving Y
with the difference of their corrections simultaneously calibrates
both affine factors.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {K : Type} [Field K] (x y : Arc K) (c : Row) (z : K)

def crossSlope := (x.cal c z).z - (y.cal c 0).z
def crossY := C (bridge x y) + X^3*C (bridge x y*crossSlope x y c z)
def crossG := crossY x y c z*C y.a - arcZ*C x.a

lemma cross_rule :
    crossY x y c z * (1+y.x) + crossG x y c z =
      arcZ * (1+x.x+crossG x y c z) := by
  unfold crossG arcZ Arc.x
  ring

lemma cross_y_slot :
    Slot (crossY x y c z) (bridge x y) 0 (bridge x y*crossSlope x y c z) :=
  ⟨C _,by simp [crossY],eval_C⟩

lemma cross_y_pow (n : ℕ) :
    Slot (crossY x y c z ^ n) (bridge x y ^ n) 0
      (bridge x y ^ n * n * crossSlope x y c z) := by
  induction n with
  | zero => simpa using (slot_one (K:=K))
  | succ n ih =>
    have k := ih.mul (cross_y_slot x y c z)
    rw [pow_succ,pow_succ,Nat.cast_succ]
    convert k using 1 <;> ring

def crossFactor (w : Arc K) (j : Tag) := x.Urow j.2 +
  w.x * crossY x y c z ^ j.2.card * arcZ^j.1 * y.Urow j.2

lemma cross_lit_rule (w : Arc K) (j : Tag) :
    litTerm x.x y.x (crossY x y c z) arcZ w.x j =
      X^(3*j.2.card) * crossFactor x y c z w j := by
  rw [litTerm,x.Urow_rule,y.Urow_rule,crossFactor]
  ring

variable {x y c}

lemma Cross.factor_zero (k : Cross x y c) (w : Arc K) (j : Tag) :
    eval 0 (crossFactor x y c z w j) = shiftTerm x y j.2 := by
  simp only [crossFactor,eval_add,eval_mul,eval_pow,(x.Urow_slot k.first.away _).eval,
    (y.Urow_slot k.other.away _).eval,w.x_slot.eval,(cross_y_slot x y c z).eval]
  simp [shiftTerm,arcZ,sub_eq_add_neg]

variable [CharZero K]

lemma Cross.tuned (k : Cross x y c) {d : Row} (a : x.hit d) (b : y.hit d) :
    (d.card:K)*crossSlope x y c z + y.E d = x.E d + d.card*z := by
  have l := ((k.first.ready k.valid k.left z).tune d a).2
  have r := ((k.other.ready k.valid k.right 0).tune d b).2
  rw [x.cal_E] at l
  rw [y.cal_E] at r
  unfold crossSlope
  linear_combination l-r

lemma Cross.factor_start (k : Cross x y c) (w : Arc K) (j : Tag)
    (a : x.hit j.2) (b : y.hit j.2) :
    Starts 3 (x.A j.2 * (w.a-j.2.card*z-j.1)) (crossFactor x y c z w j) := by
  have h := (x.Urow_slot k.first.away j.2).add
    (((w.x_slot.mul (cross_y_pow x y c z j.2.card)).mul (slot_z_pow j.1)).mul
      (y.Urow_slot k.other.away j.2))
  apply Slot.cube
  unfold crossFactor arcZ
  convert h using 1
  · linear_combination k.relate a b
  · ring
  have e := k.tuned z a b
  rw [←k.relate a b]
  linear_combination (bridge x y ^ j.2.card * y.A j.2) * e

end D7.State
