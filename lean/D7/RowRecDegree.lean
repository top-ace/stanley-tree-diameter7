import D7.RowRecProducts

/-!
# Degree bounds for coefficients and divided columns

Each factor of the input has total degree at most one in (t,v).
An input jet of order at least the number of rows is therefore constant.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

lemma input_cons (z : ℕ → ℚ) (c : Row) (A : Side) :
    input z (c ::ₘ A) = (X+C (form (direction z) c))*input z A := by
  rw [input,full,Multiset.map_cons,product_cons]; rfl

lemma input_step (z : ℕ → ℚ) (c : Row) (A : Side) (k : ℕ) :
    jet (k+1) (input z (c ::ₘ A)) =
      lin c.card * jet (k+1) (input z A) + C (form z c)*jet k (input z A) := by
  apply Polynomial.funext
  intro v
  rw [jet_eval,input_cons,eval_mul,eval_add,eval_X,eval_C,form_direction,←add_assoc,
    ←map_add,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_mul,lin,
    eval_add,eval_mul,eval_add,eval_X,eval_C,eval_mul,eval_C,jet_eval,jet_eval]

lemma input_bound (z : ℕ → ℚ) (A : Side) (k i : ℕ) (high : A.card<k+i) :
    (jet k (input z A)).coeff i=0 := by
  induction A using Multiset.induction_on generalizing k i with
  | empty =>
    rw [jet_coeff]
    have e : input z 0=1 := by simp [input,full,product]
    rw [e]
    cases i with
    | zero =>
      have hk : k≠0 := by omega
      simp [coeff_one,hk]
    | succ i => simp [coeff_one]
  | cons c A ih =>
    rw [Multiset.card_cons] at high
    cases k with
    | zero =>
      rw [jet_base]
      apply coeff_eq_zero_of_natDegree_lt
      rw [base_degree,profile_card,Multiset.card_cons]
      omega
    | succ k =>
      rw [input_step,lin,add_mul,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,
        ih k i (by omega),ih (k+1) i (by omega),mul_zero,mul_zero,add_zero,add_zero]
      cases i with
      | zero => rw [coeff_X_mul_zero]
      | succ i => rw [coeff_X_mul,ih (k+1) i (by omega)]

lemma high_div_zero (z : ℕ → ℚ) (A : Side) {k : ℕ} (high : A.card≤k) :
    (jet k (input z A)).divX=0 := by
  ext i
  rw [coeff_divX,input_bound z A k (i+1) (by omega),coeff_zero]

lemma natDegree_column (L : Multiset ℕ) (k : ℕ) (f : ℕ → ℚ)
    (hf : supported L k f) :
    (column L k f).natDegree ≤ L.card-k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [column,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro p hp
  rw [coeff_C_mul]
  rcases lt_or_ge (L.count p) k with lt|ge
  · rw [hf p lt,zero_mul]
  · have hk : kernel L k p ≠ 0 := by
      intro h
      have e := kernel_clear L k p ge
      rw [h,mul_zero] at e
      exact (base_monic L).ne_zero e.symm
    have hd := congrArg natDegree (kernel_clear L k p ge)
    rw [natDegree_mul (pow_ne_zero _ (show lin p ≠ 0 from X_add_C_ne_zero _)) hk,
      natDegree_pow,lin,natDegree_X_add_C,mul_one,base_degree] at hd
    rw [coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]

lemma column_strict {L : Multiset ℕ} {k : ℕ} {f : ℕ → ℚ}
    (pos : 0<L.card) (hk : 0<k) (hf : supported L k f) :
    (column L k f).natDegree < (base L).natDegree := by
  rw [base_degree]
  exact (natDegree_column L k f hf).trans_lt (by omega)

lemma constant_multiple {L : Multiset ℕ} {k : ℕ} {f : ℕ → ℚ}
    (pos : 0<L.card) (hk : 0<k) (hf : supported L k f)
    (hn : column L k f ≠ 0) (a : ℚ) : column L k f ≠ C a * base L := by
  intro h
  exact hn (eq_zero_of_dvd_of_natDegree_lt (by rw [h]; exact dvd_mul_left _ _)
    (column_strict pos hk hf))

end D7.RowRec
