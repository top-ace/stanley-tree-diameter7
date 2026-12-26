import D7.RowRecNewton
import D7.RowRecPerturb

/-!
# Coefficient extraction through the rising-product operators

The inner variable is t, the outer variable is v. We set x_i=1+t z_i
and express both operators in v=u+1. At the first order where the input
changes, every nonconstant term of the change of basis is too late.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

abbrev Bi := Poly[X]

def jet (k : ℕ) (P : Bi) : Poly :=
  P.sum fun n a => C (a.coeff k) * X^n

lemma jet_coeff (k : ℕ) (P : Bi) (n : ℕ) :
    (jet k P).coeff n = (P.coeff n).coeff k := by
  rw [jet,coeff_sum,sum_def,Finset.sum_eq_single n]
  · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro i _ hi
    rw [coeff_C_mul_X_pow,ite_eq_right hi.symm]
  · intro hn
    rw [notMem_support_iff.mp hn,coeff_zero,map_zero,zero_mul,coeff_zero]

lemma jet_sub (k : ℕ) (P Q : Bi) : jet k (P-Q) = jet k P - jet k Q := by
  ext n
  rw [jet_coeff,coeff_sub,coeff_sub,coeff_sub,jet_coeff,jet_coeff]

lemma jet_div (k : ℕ) (P : Bi) : jet k P.divX = (jet k P).divX := by
  ext n
  rw [jet_coeff,coeff_divX,coeff_divX,jet_coeff]

lemma jet_eval (k : ℕ) (P : Bi) (v : ℚ) :
    eval v (jet k P) = (eval (C v) P).coeff k := by
  rw [jet,sum_def,eval_finsetSum,eval_eq_sum (x:=C v),coeff_sum,sum_def]
  simp only [eval_mul,eval_C,eval_pow,eval_X,←map_pow,coeff_mul_C]

lemma jet_low {k : ℕ} {P : Bi} (low : ∀ j, j<k → jet j P = 0) (n : ℕ) :
    X^k ∣ P.coeff n := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [←jet_coeff,low j hj,coeff_zero]

lemma first_factor {a : Poly} {k : ℕ} (ha : X^k ∣ a) (b : Poly) :
    (a*b).coeff k = a.coeff k * eval 0 b := by
  obtain ⟨q,rfl⟩ := ha
  rw [mul_assoc,coeff_X_pow_mul',coeff_X_pow_mul',ite_eq_left le_rfl,ite_eq_left le_rfl,
    Nat.sub_self,coeff_zero_eq_eval_zero,eval_mul,coeff_zero_eq_eval_zero]

def displacement (z : ℕ → ℚ) (i : ℕ) : Poly := C (z i)*X
def direction (z : ℕ → ℚ) (i : ℕ) : Poly := 1+displacement z i

lemma displacement_zero (z : ℕ → ℚ) (h n : ℕ) (v : ℚ) :
    eval 0 (eval (C v) (rising (displacement z) h n)) = v^n := by
  rw [eval_rising,eval_prod]
  simp [displacement,eval_mul]

theorem first_transform (z : ℕ → ℚ) (h k : ℕ) (P : Bi)
    (low : ∀ j, j<k → jet j P=0) :
    jet k (transform (displacement z) h P) = jet k P := by
  apply Polynomial.funext
  intro v
  rw [jet_eval,transform_apply,eval_sum,coeff_sum,jet,sum_def,sum_def,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro n _
  rw [eval_mul,eval_C,first_factor (jet_low low n),displacement_zero,eval_mul,eval_C,
    eval_pow,eval_X]

lemma translate_transform (z : ℕ → ℚ) (h : ℕ) (P : Bi) :
    (transform (direction z) h P).comp (X-1) = transform (displacement z) h P := by
  rw [transform_apply,transform_apply,sum_def,sum_def,sum_comp]
  apply Finset.sum_congr rfl
  intro n _
  rw [mul_comp,C_comp,rising,rising,prod_comp]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [add_comp,X_comp,C_comp,direction,map_add,map_one]
  ring

def delta (z : ℕ → ℚ) (A B : Side) : Bi := full (direction z) A - full (direction z) B

lemma div_sub {R : Type*} [CommRing R] (P Q : R[X]) : (P-Q).divX = P.divX - Q.divX := by
  ext n
  simp only [coeff_divX,coeff_sub]

theorem first_F (z : ℕ → ℚ) (h k : ℕ) (A B : Side)
    (low : ∀ j, j<k → jet j (delta z A B)=0) :
    jet k ((F h (direction z) A - F h (direction z) B).comp (X-1)) =
      jet k (delta z A B) := by
  rw [F,F,←map_sub,translate_transform]
  exact first_transform z h k _ low

theorem first_G (z : ℕ → ℚ) (k : ℕ) (A B : Side)
    (low : ∀ j, j<k → jet j (delta z A B)=0) :
    jet k ((G (direction z) A - G (direction z) B).comp (X-1)) =
      (jet k (delta z A B)).divX := by
  rw [G,G,←map_sub,←div_sub,translate_transform,←jet_div]
  apply first_transform
  intro j hj
  rw [jet_div,←delta,low j hj]
  simp

end D7.RowRec
