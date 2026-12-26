import D7.RowRecShift

/-! # The quadratic coefficient of the residue matrix -/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {R : Type} [CommRing R] (P : UnitsAt R)

def metric (i j : ℕ) := denom P i*denom P j*P.w (i+j)

lemma matrix_value (r : R) (i j : ℕ) :
    matrix (dial P 0 r) i j =
      denom P i*denom P j*(P.w (i+j+2) - 2*r*P.w (i+j+1) +r^2*P.w (i+j)) := by
  rw [matrix,term,term,dial_b]
  by_cases hi : i=0
  · subst i; simp [denom]
  by_cases hj : j=0
  · subst j; simp [denom]
  have e : Hub.edgeVar r*(C (denom P i)*X^i) * (Hub.edgeVar r*(C (denom P j)*X^j)) =
      C (denom P i*denom P j) *
        (X^(i+j+2)-C (2*r)*X^(i+j+1)+C (r^2)*X^(i+j)) := by
    simp [Hub.edgeVar,pow_add,map_ofNat]
    ring
  rw [show (dial P 0 r).u=r from rfl,show (dial P 0 r).w=P.w from rfl,e,
    Hub.scalar,map_add,map_sub,Hub.scalar,Hub.scalar,Hub.psi,
    Hub.phi_power _ _ _ (by omega),Hub.phi_power _ _ _ (by omega),
    Hub.phi_power _ _ _ (by omega)]

lemma ratios_up : ratios P.up=C ∘ ratios P := by
  funext i
  by_cases hi : 2 ≤ i <;> simp [ratios,hi,UnitsAt.up]

lemma denom_up (i : ℕ) : denom P.up i=C (denom P i) := by
  by_cases hi : 2 ≤ i <;> simp [denom,hi,UnitsAt.up]

lemma matrix_polynomial (i j : ℕ) :
    matrix (dial P.up 0 X) i j =
      C (denom P i*denom P j*P.w (i+j+2)) +
      X*C (-2*(denom P i*denom P j*P.w (i+j+1))) + X^2*C (metric P i j) := by
  rw [matrix_value,denom_up,denom_up,metric]
  simp [UnitsAt.up,map_ofNat]
  ring

lemma matrix_coeff (i j : ℕ) : (matrix (dial P.up 0 X) i j).coeff 2=metric P i j := by
  rw [matrix_polynomial]
  simp

lemma matrix_bound (i j : ℕ) : (matrix (dial P.up 0 X) i j).natDegree≤2 := by
  rw [matrix_polynomial]
  compute_degree!

variable [Algebra ℚ R]

lemma mask_C (W : Side) (I : Row) (z : ℕ → R) (n : ℕ) :
    mask W I (C ∘ z) n = C (mask W I z n) := by
  rw [mask,mask,mass,mass,map_multiset_sum,Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro c _
  rw [Function.comp_apply,map_mul,map_pow,specialize_form]
  rfl

lemma contraction_lead (W : Side) (S : Finset ℕ) (n : ℕ) :
    (contraction (matrix (dial P.up 0 X)) W S (ratios P.up) n).coeff 2 =
      contraction (metric P) W S (ratios P) n := by
  simp only [contraction,finsetSum_coeff,ratios_up,mask_C,coeff_mul_C,matrix_coeff]

lemma contraction_low (W : Side) (S : Finset ℕ) (n : ℕ) :
    (contraction (matrix (dial P.up 0 X)) W S (ratios P.up) n).natDegree≤2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [contraction,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [ratios_up,mask_C,coeff_mul_C,coeff_eq_zero_of_natDegree_lt
    ((matrix_bound P i j).trans_lt hk),zero_mul]

lemma diff_low (W U : Side) (S : Finset ℕ) (n : ℕ) :
    (diffMatrix P.up X S W U n).natDegree≤2 :=
  (natDegree_sub_le _ _).trans (max_le (contraction_low P W S n) (contraction_low P U S n))

lemma diff_lead (W U : Side) (S : Finset ℕ) (n : ℕ) :
    (diffMatrix P.up X S W U n).coeff 2 =
      contraction (metric P) W S (ratios P) n - contraction (metric P) U S (ratios P) n := by
  rw [diffMatrix,coeff_sub,contraction_lead,contraction_lead]

end D7.RowRec
