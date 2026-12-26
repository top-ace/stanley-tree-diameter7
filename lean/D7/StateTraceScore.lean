import D7.StateTraceCore

/-!
# Logarithmic first coefficients over the dual numbers

A score consists of the constant term, its invertibility, and the
first coefficient divided by the constant. Only the score of a zero
row requires the abstract inverse of a unit.
-/

noncomputable section
namespace D7.State
open Polynomial D7.Trunk

def Scored (p : TracePoly) (u d : Jet) : Prop :=
  eval 0 p = u ∧ IsUnit u ∧ p.coeff 1 = u*d

def score (p : TracePoly) := Ring.inverse (eval 0 p) * p.coeff 1

variable {p q : TracePoly} {u v a b d : Jet}

lemma Scored.unit (h : Scored p u a) : IsUnit u := h.2.1

lemma scored (h : eval 0 p = u) (hu : IsUnit u) : Scored p u (score p) := by
  refine ⟨h,hu,?_⟩
  rw [score,h,←mul_assoc,Ring.mul_inverse_cancel _ hu,one_mul]

lemma Scored.unique (h : Scored p u a) (k : Scored p v b) : a=b := by
  have e := h.1.symm.trans k.1
  exact h.unit.mul_left_cancel (h.2.2.symm.trans (k.2.2.trans (by rw [e])))

lemma Scored.of_eq (h : Scored p u a) (k : Scored q v b) (he : p=q) : a=b :=
  h.unique (he.symm ▸ k)

lemma first_mul_coeff (p q : TracePoly) :
    (p*q).coeff 1 = eval 0 p * q.coeff 1 + p.coeff 1 * eval 0 q := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_succ,Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]
  simp only [zero_add,coeff_zero_eq_eval_zero]

lemma Scored.mul (h : Scored p u a) (k : Scored q v b) : Scored (p*q) (u*v) (a+b) := by
  refine ⟨by rw [eval_mul,h.1,k.1],h.unit.mul k.unit,?_⟩
  rw [first_mul_coeff,h.1,k.1,h.2.2,k.2.2]
  ring

lemma Scored.mix (h : Scored p u a) (k : Scored q v b) (hd : IsUnit (u+v))
    (e : (u+v)*d = v) : Scored (p+q) (u+v) (a+d*(b-a)) := by
  refine ⟨by rw [eval_add,h.1,k.1],hd,?_⟩
  rw [coeff_add,h.2.2,k.2.2]
  linear_combination -(b-a)*e

lemma scored_const (h : IsUnit u) : Scored (C u) u 0 := by
  exact ⟨eval_C,h,by simp⟩

lemma scored_one : Scored 1 1 0 := by simpa using scored_const (isUnit_one (M:=Jet))

lemma scored_needle (a : Jet) : Scored (needle a) (-1) (-a) :=
  ⟨by simp [needle],isUnit_one.neg,by rw [needle,coeff_sub,coeff_C_mul,coeff_one,coeff_X]; simp⟩

lemma scored_pow (n : ℕ) : Scored ((1+X)^n) 1 (n:Jet) := by
  induction n with
  | zero => simpa using scored_one
  | succ n ih =>
    have g : Scored (1+X) 1 1 :=
      ⟨by simp,isUnit_one,by rw [coeff_add,coeff_one,coeff_X]; simp⟩
    rw [pow_succ]
    simpa using ih.mul g

lemma unit_two : IsUnit (2:Jet) :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr (show (2:ℚ) ≠ 0 by norm_num))

lemma scored_two (n : ℕ) : Scored (2^n) (2^n) 0 := by
  simpa only [map_pow,map_ofNat] using scored_const (unit_two.pow n)

lemma scored_prod {ι : Type} (l : Multiset ι)
    (f : ι → TracePoly) (u d : ι → Jet) (h : ∀ i ∈ l, Scored (f i) (u i) (d i)) :
    Scored (l.map f).prod (l.map u).prod (l.map d).sum := by
  induction l using Multiset.induction_on with
  | empty => simpa using scored_one
  | cons i l ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.prod_cons]
    exact (h i (Multiset.mem_cons_self _ _)).mul
      (ih fun j hj => h j (Multiset.mem_cons_of_mem hj))

end D7.State
