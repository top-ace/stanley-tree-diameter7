import D7.StateArcExchange

/-!
# Two generic parameters

Choose two independent copies of the root. Equality of the two
normalized values for a row can occur only at the prescribed
ratio. This is the only independence property needed in the
comparison of initial terms.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {K : Type} [Field K] {x y : Arc K} {c : Row}

structure Cross (x y : Arc K) (c : Row) : Prop where
  valid : validRow c
  first : x.Generic
  other : y.Generic
  left : x.hit c
  right : y.hit c
  distinct : ∀ d : Row, ∀ n : ℕ, x.A d * y.b^n = y.A d * x.b^n →
    d.card = n ∧ d.card • c = c.card • d

def bridge (x y : Arc K) := x.b / y.b
def shiftTerm (x y : Arc K) (d : Row) := x.A d - bridge x y ^ d.card * y.A d
def transferCost (x y : Arc K) (s : Side) := x.cost s / y.cost s

lemma Arc.Generic.nonzero (h : x.Generic) (hc : validRow c) (e : x.hit c) : x.b ≠ 0 := by
  intro k
  apply x.A_nonzero h.away c
  rw [show x.A c = _ from e,k,zero_pow hc.1.ne']

lemma Arc.Generic.cost (h : x.Generic) (hc : validRow c) (e : x.hit c) (s : Side) :
    x.cost s ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (h.nonzero hc e)) (x.A_nonzero h.away _)

lemma Cross.xb (k : Cross x y c) : x.b ≠ 0 := k.first.nonzero k.valid k.left
lemma Cross.yb (k : Cross x y c) : y.b ≠ 0 := k.other.nonzero k.valid k.right
lemma Cross.shift (k : Cross x y c) : bridge x y ≠ 0 := div_ne_zero k.xb k.yb

lemma Cross.dist (k : Cross x y c) : bridge x y ≠ 1 := by
  intro h
  have e := (div_eq_one_iff_eq k.yb).mp h
  have f := k.distinct 0 1 (by simp [Arc.A,e])
  exact Nat.zero_ne_one f.1

lemma Cross.transverse (k : Cross x y c) : bridge x y * y.a ≠ x.a := by
  intro h
  unfold bridge at h
  have hn := k.yb
  field_simp at h
  have e : x.A {0} * y.b^1 = y.A {0} * x.b^1 := by
    simp [Arc.A]
    linear_combination -h
  have g := (k.distinct _ _ e).2
  rw [Multiset.card_singleton,one_smul] at g
  have i : 0 ∈ c := by
    rw [g]
    exact Multiset.mem_nsmul.mpr ⟨k.valid.1.ne',by simp⟩
  exact Nat.lt_irrefl _ (k.valid.2 _ i)

lemma Cross.shift_ne (k : Cross x y c) {s : Side} (a : Avoids c s)
    {j : Tag} (hj : j ∈ positive s) : shiftTerm x y j.2 ≠ 0 := by
  intro e
  rw [shiftTerm,sub_eq_zero,bridge,div_pow] at e
  have hn := pow_ne_zero j.2.card k.yb
  have g : x.A j.2 * y.b^j.2.card = y.A j.2 * x.b^j.2.card := by
    rw [e]
    field_simp
  exact a j hj (k.distinct _ _ g).2

lemma Cross.cost_left (k : Cross x y c) (s : Side) : x.cost s ≠ 0 :=
  k.first.cost k.valid k.left _
lemma Cross.cost_right (k : Cross x y c) (s : Side) : y.cost s ≠ 0 :=
  k.other.cost k.valid k.right _

lemma Cross.normal (k : Cross x y c) (s : Side) :
    x.A (direct s) * transferCost x y s = bridge x y ^ effective s * y.A (direct s) := by
  have hn := x.A_nonzero k.first.away (direct s)
  have hg := y.A_nonzero k.other.away (direct s)
  have hb := k.yb
  unfold transferCost Arc.cost bridge
  rw [div_pow]
  field_simp

lemma Cross.not_one (k : Cross x y c) {s : Side} (h : positive s ≠ 0) :
    transferCost x y s ≠ 1 := by
  intro e
  have g := k.normal s
  rw [e,mul_one,bridge,div_pow] at g
  have a : x.A (direct s) * y.b^effective s = y.A (direct s) * x.b^effective s := by
    have hn := k.yb
    rw [g]
    field_simp
  have i := (k.distinct _ _ a).1
  have j := Multiset.card_pos.mpr h
  unfold effective at i
  omega

lemma Cross.relate (k : Cross x y c) {d : Row} (a : x.hit d) (b : y.hit d) :
    bridge x y ^ d.card * y.A d = x.A d := by
  unfold Arc.hit at a b
  rw [a,b,bridge,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ k.yb)]

end D7.State
