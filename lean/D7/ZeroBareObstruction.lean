import D7.ZeroBareColumns

/-!
# A degree obstruction to changing the combined direct terminal list

After clearing the zero-child factors the incidence identity reads
A D = B E. Here D is a polynomial in Z alone and E is the change
at the distinguished leaf. At Y = 1, A vanishes and B does not.
Taking leading coefficients in Z and cancelling one factor 1-Y
then proves that D vanishes whenever the centre weights differ.
-/

noncomputable section
open Polynomial
namespace D7.Zero

def centreColumn (d b : ℕ) (M : Weights) :=
  C ((X:R)^d * (1-X^b)) * reducedProduct 0 M

def differenceColumn (d b : ℕ) (M : Weights) :=
  C ((X:R)^d) * reducedProduct 0 M - C ((X:R)^b) * reducedProduct 1 M

variable {M : Weights} {d b : ℕ}

lemma centre_column_top (d b : ℕ) (h : Positive M) :
    (centreColumn d b M).leadingCoeff = X^d * (1-X^b) * geometricProduct M := by
  rw [centreColumn,leadingCoeff_mul,leadingCoeff_C,(reduced_top 0 h).2]

lemma difference_column_top (h : Positive M) (hne : d ≠ b) :
    (differenceColumn d b M).leadingCoeff = (X^d-X^b) * geometricProduct M := by
  have hx (j : ℕ) : (X:R)^j ≠ 0 := pow_ne_zero _ X_ne_zero
  have hd : (C ((X:R)^d)*reducedProduct 0 M).degree =
      (C ((X:R)^b)*reducedProduct 1 M).degree := by
    rw [degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr (hx _)) (reduced_ne 0 h)),
      degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr (hx _)) (reduced_ne 1 h)),
      natDegree_C_mul (hx _),natDegree_C_mul (hx _),(reduced_top 0 h).1,(reduced_top 1 h).1]
  have hl : (C ((X:R)^d)*reducedProduct 0 M).leadingCoeff ≠
      (C ((X:R)^b)*reducedProduct 1 M).leadingCoeff := by
    rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_C,
      (reduced_top 0 h).2,(reduced_top 1 h).2]
    exact fun e => hne (power_inj (mul_right_cancel₀ (geometric_product_ne h) e))
  rw [differenceColumn,leadingCoeff_sub_of_degree_eq hd hl,leadingCoeff_mul,leadingCoeff_mul,
    leadingCoeff_C,leadingCoeff_C,(reduced_top 0 h).2,(reduced_top 1 h).2,sub_mul]

lemma centre_column_one (d b : ℕ) (M : Weights) :
    unitY (centreColumn d b M) = 0 := by
  rw [centreColumn,_root_.map_mul,unitY_C,eval_mul,eval_sub,eval_X_pow,eval_X_pow,eval_one,
    one_pow,one_pow,sub_self,mul_zero,_root_.map_zero,zero_mul]

lemma difference_column_one (d b : ℕ) (h : M ≠ 0) :
    unitY (differenceColumn d b M) ≠ 0 := by
  intro e
  have k := congrArg (eval 1) e
  rw [differenceColumn,_root_.map_sub,_root_.map_mul,_root_.map_mul,unitY_C,unitY_C,
    eval_sub,eval_mul,eval_mul,eval_C,eval_C,unitY_product,unitY_product,eval_X_pow,eval_X_pow,
    eval_zero,eval_one,one_pow,one_pow,neg_zero,
    zero_pow (mt Multiset.card_eq_zero.mp h),one_mul,one_mul,zero_sub,neg_eq_zero] at k
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) k

lemma column_difference_identity (d b : ℕ) :
    (X:R)^d-X^b=(1-X)*(geometric b-geometric d) := by
  rw [mul_sub,geometric_identity,geometric_identity]
  ring

lemma reduced_top_test {δ E : R} (hb : 0 < b) (he : eval 1 E=0)
    (k : (X^d*(1-X^b))*δ = (X^d-X^b)*E) : eval 1 δ = 0 := by
  rw [←geometric_identity,column_difference_identity,mul_left_comm,mul_assoc,
    mul_assoc (1-X)] at k
  have hn : (1-X:R) ≠ 0 := by simpa [onPoly] using on_ne ℚ (by decide : 0 < 1)
  have eq := mul_left_cancel₀ hn k
  have r := congrArg (eval 1) eq
  simp only [eval_mul,eval_X_pow,one_pow,one_mul,geometric_one,he,mul_zero] at r
  exact (mul_eq_zero.mp r).resolve_left (Nat.cast_ne_zero.mpr hb.ne')

theorem reduced_no_change (h : Positive M) (hm : M≠0) (hb : 0<b) (hne : d≠b)
    {δ : R} {E : B}
    (e : centreColumn d b M * δ.map C = differenceColumn d b M * E) : δ=0 := by
  have he := congrArg unitY e
  rw [_root_.map_mul,_root_.map_mul,centre_column_one,zero_mul] at he
  have hz := (mul_eq_zero.mp he.symm).resolve_left (difference_column_one _ _ hm)
  have he0 : eval 1 E.leadingCoeff = 0 := by
    rw [←coeff_natDegree,←unitY_coefficient,hz,coeff_zero]
  have hl := congrArg leadingCoeff e
  rw [leadingCoeff_mul,leadingCoeff_mul,centre_column_top _ _ h,
    difference_column_top h hne,mul_right_comm,mul_right_comm (_-_:R)] at hl
  have hc := reduced_top_test hb he0 (mul_right_cancel₀ (geometric_product_ne h) hl)
  rw [leadingCoeff_map,eval_C,leadingCoeff_eq_zero] at hc
  exact hc

end D7.Zero
