import D7.StateArcInitial

/-!
# A polynomial curve for a moving positive-child root

Take Z = 1 + T³, X = a T³ - 1, V = T - 1 and Y = T² B.
The normalized factors at a terminal are Uᵢ and Wᵢ, respectively.
Including Y in Wᵢ puts the common power T³ on both sides.
-/

noncomputable section
namespace D7.State
open Polynomial D7.Trunk

structure Arc (K : Type) where
  a : K
  b : K
  n : K
  z : K

variable {K : Type} [Field K] (r : Arc K)

def Arc.x := C r.a * X^3 - 1
def arcV : K[X] := X-1
def arcZ : K[X] := 1+X^3
def Arc.base := C r.b + X^2*C (r.b*r.n) + X^3*C (r.b*r.z)
def Arc.y := X^2 * r.base
def Arc.g := r.base - C r.a * arcZ

lemma Arc.rule : r.y * (1+arcV) + r.g = arcZ * (1+r.x+r.g) := by
  unfold Arc.y arcV Arc.g arcZ Arc.x
  ring

def Arc.U : ℕ → K[X]
  | 0 => C r.a
  | i+1 => U i * arcZ - 1

def Arc.W : ℕ → K[X]
  | 0 => r.base
  | i+1 => W i * arcZ - X^2 * r.base

def Arc.bias : ℕ → K
  | 0 => 0
  | i+1 => (r.a - (i:K)) + bias i

lemma Arc.U_rule (i : ℕ) : 1+r.x*arcZ^i = X^3 * r.U i := by
  induction i with
  | zero => simp [Arc.x,Arc.U]
  | succ i ih =>
    rw [pow_succ,Arc.U]
    unfold arcZ at *
    linear_combination (1+X^3)*ih

lemma Arc.W_rule (i : ℕ) : r.y * (1 + arcV * arcZ^i) = X^3 * r.W i := by
  induction i with
  | zero => simp [Arc.y,arcV,Arc.W]; ring
  | succ i ih =>
    rw [pow_succ,Arc.W]
    unfold arcZ Arc.y at *
    linear_combination (1+X^3)*ih

lemma Arc.base_slot : Slot r.base r.b (r.b*r.n) (r.b*r.z) := ⟨_,rfl,eval_C⟩

lemma Arc.x_slot : Slot r.x (-1) 0 r.a := ⟨C r.a,by simp [Arc.x]; ring,eval_C⟩

lemma Arc.U_slot (i : ℕ) : Slot (r.U i) (r.a-i) 0 (r.bias i) := by
  induction i with
  | zero => simpa [Arc.U,Arc.bias] using slot_const r.a
  | succ i ih =>
    have h := (ih.mul slot_z).add (slot_const (-1))
    simpa [Arc.U,Arc.bias,arcZ,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using h

lemma Arc.shift_slot : Slot (-(X^2*r.base)) 0 (-r.b) 0 := by
  refine ⟨-X*(C (r.b*r.n)+X*C (r.b*r.z)),?_,by simp⟩
  simp only [Arc.base,map_zero,map_neg]
  ring

lemma Arc.W_slot (i : ℕ) :
    Slot (r.W i) r.b (r.b*(r.n-i)) (r.b*(r.z+i)) := by
  induction i with
  | zero => simpa [Arc.W] using r.base_slot
  | succ i ih =>
    have h := (ih.mul slot_z).add r.shift_slot
    rw [Arc.W,sub_eq_add_neg,Nat.cast_succ,arcZ]
    convert h using 1 <;> ring

def Arc.Urow (c : Row) := (c.map r.U).prod
def Arc.Wrow (c : Row) := (c.map r.W).prod
def Arc.A (c : Row) := (c.map fun i : ℕ => r.a-i).prod
def Arc.E (c : Row) := (c.map fun i : ℕ => r.bias i / (r.a-i)).sum

lemma Arc.Urow_rule (c : Row) :
    terminalProd r.x arcZ c = X^(3*c.card) * r.Urow c := by
  induction c using Multiset.induction_on with
  | empty => simp [terminalProd,Arc.Urow]
  | cons i c ih =>
    rw [terminalProd,Multiset.map_cons,Multiset.prod_cons,←terminalProd,r.U_rule,ih,
      Multiset.card_cons,Nat.mul_succ,pow_add,Arc.Urow,Arc.Urow,Multiset.map_cons,
      Multiset.prod_cons,←Arc.Urow]
    ring

lemma Arc.Wrow_rule (c : Row) :
    r.y^c.card * terminalProd arcV arcZ c = X^(3*c.card) * r.Wrow c := by
  induction c using Multiset.induction_on with
  | empty => simp [terminalProd,Arc.Wrow]
  | cons i c ih =>
    rw [terminalProd,Multiset.map_cons,Multiset.prod_cons,←terminalProd,
      Multiset.card_cons,pow_succ,Nat.mul_succ,pow_add,Arc.Wrow,Multiset.map_cons,
      Multiset.prod_cons,←Arc.Wrow]
    rw [mul_comm (1 + arcV * arcZ^i),mul_mul_mul_comm,ih,r.W_rule]
    ring

lemma Arc.Urow_slot (h : ∀ i : ℕ, r.a ≠ i) (c : Row) :
    Slot (r.Urow c) (r.A c) 0 (r.A c*r.E c) := by
  induction c using Multiset.induction_on with
  | empty => simpa [Arc.Urow,Arc.A,Arc.E] using (slot_one (K:=K))
  | cons i c ih =>
    have k := (r.U_slot i).mul ih
    simp only [Arc.Urow,Arc.A,Arc.E,Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons]
    unfold Arc.Urow Arc.A Arc.E at k
    have hn := sub_ne_zero.mpr (h i)
    convert k using 1
    · ring
    field_simp
    ring

lemma Arc.Wrow_slot (c : Row) :
    Slot (r.Wrow c) (r.b^c.card)
      (r.b^c.card * (c.card*r.n - c.sum)) (r.b^c.card * (c.card*r.z + c.sum)) := by
  induction c using Multiset.induction_on with
  | empty => simpa [Arc.Wrow] using (slot_one (K:=K))
  | cons i c ih =>
    have k := (r.W_slot i).mul ih
    simp only [Arc.Wrow,Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,
      Multiset.sum_cons,Nat.cast_add,Nat.cast_succ,pow_succ]
    unfold Arc.Wrow at k
    convert k using 1 <;> ring

end D7.State
