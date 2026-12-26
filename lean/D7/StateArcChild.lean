import D7.StateArcTerminal

/-!
# Initial terms of a positive branch

On a row hit by the moving root the left state acquires the factor
a − p z − h. Its right state acquires b instead. On every other row
the right state vanishes at the degree used for the left state.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open scoped Classical

variable {K : Type} [Field K] (r : Arc K)

def Arc.hit (c : Row) := r.A c = r.b^c.card
def Arc.depth (c : Row) := if r.hit c then 3 else 0
def Arc.weight (c : Row) := if r.hit c then r.A c else r.A c - r.b^c.card
def Arc.lin (z : K) (p : Tag) := if r.hit p.2 then r.a - p.2.card*z - p.1 else 1
def Arc.flag (p : Tag) := if r.hit p.2 then r.b else 0

def Arc.Tuned (z : K) (c : Row) : Prop :=
  r.hit c → (c.card:K)*r.n = c.sum ∧ (c.card:K)*r.z + c.sum = r.E c + c.card*z

def Arc.factor (w : K[X]) (p : Tag) :=
  r.Urow p.2 + w * arcZ^p.1 * r.Wrow p.2

lemma Arc.lit_rule (w : K[X]) (p : Tag) :
    litTerm r.x arcV r.y arcZ w p = X^(3*p.2.card) * r.factor w p := by
  rw [litTerm,r.Urow_rule,Arc.factor]
  linear_combination w * arcZ^p.1 * r.Wrow_rule p.2

lemma Arc.left_slot {z : K} {p : Tag} (h : ∀ i : ℕ, r.a ≠ i) (k : r.Tuned z p.2)
    (e : r.hit p.2) :
    Slot (r.factor r.x p) 0 0 (r.A p.2*(r.a - p.2.card*z - p.1)) := by
  have m := (r.Urow_slot h p.2).add ((r.x_slot.mul (slot_z_pow p.1)).mul (r.Wrow_slot p.2))
  obtain ⟨k₁,k₂⟩ := k e
  unfold Arc.hit at e
  rw [k₁,k₂,←e] at m
  unfold Arc.factor arcZ
  convert m using 1 <;> ring

lemma Arc.factor_zero (w : K[X]) (hw : eval 0 w = -1) (p : Tag)
    (h : ∀ i : ℕ, r.a ≠ i) :
    eval 0 (r.factor w p) = r.A p.2 - r.b^p.2.card := by
  simp only [Arc.factor,eval_add,eval_mul,eval_pow,hw,
    (r.Urow_slot h _).eval,(r.Wrow_slot _).eval]
  simp [arcZ,sub_eq_add_neg]

lemma Arc.left_start {z : K} (p : Tag) (h : ∀ i : ℕ, r.a ≠ i) (k : r.Tuned z p.2) :
    Starts (r.depth p.2) (r.weight p.2*r.lin z p) (r.factor r.x p) := by
  by_cases e : r.hit p.2
  · simp only [Arc.depth,Arc.weight,Arc.lin,ite_eq_left e]
    exact (r.left_slot h k e).cube
  simp only [Arc.depth,Arc.weight,Arc.lin,ite_eq_right e,mul_one]
  exact starts_zero (r.factor_zero _ r.x_slot.eval _ h)

lemma Arc.right_direct (p : Tag) (h : ∀ i : ℕ, r.a ≠ i) (e : r.hit p.2) :
    Starts 1 (r.A p.2) (r.factor arcV p) := by
  have m := (r.Urow_slot h p.2).add
    (((slot_const (-1:K)).mul (slot_z_pow p.1)).mul (r.Wrow_slot p.2))
  unfold Arc.hit at e
  rw [←e] at m
  simp only [neg_mul,one_mul,add_neg_cancel,map_neg,map_one] at m
  have hv := m.vanish
  have right : Starts 1 (r.A p.2) (X * (arcZ^p.1 * r.Wrow p.2)) := by
    refine ⟨_,by rw [pow_one],?_⟩
    rw [eval_mul,(r.Wrow_slot _).eval,←e]
    simp [arcZ]
  have g := hv.add right
  rw [zero_add] at g
  convert g using 1
  unfold Arc.factor arcV arcZ
  ring

lemma Arc.right_start (p : Tag) (h : ∀ i : ℕ, r.a ≠ i) :
    Starts (r.depth p.2) (r.weight p.2*r.flag p) (r.y*r.factor arcV p) := by
  by_cases e : r.hit p.2
  · simp only [Arc.depth,Arc.weight,Arc.flag,ite_eq_left e]
    have k : Starts 2 r.b r.y := ⟨_,rfl,r.base_slot.eval⟩
    have ht := k.mul (r.right_direct p h e)
    rw [show 2+1=3 from rfl,mul_comm r.b] at ht
    exact ht
  simp only [Arc.depth,Arc.flag,ite_eq_right e,mul_zero]
  exact starts_zero (by simp [Arc.y])

end D7.State
