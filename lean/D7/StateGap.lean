import D7.StateLaw

/-!
# A necessary strict inequality for the replacement child

At X = 0 all positive zero weights disappear. At X = 1 they count
the children. Together the two evaluations force the direct list on
the second side to be nonempty and force a strict increase in the
sum of its terminal labels after replacement.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

lemma normalize_balance {x : ℚ} (hx : 0 < x) (h1 : x < 1) (n : ℕ) (a b : ℚ)
    (h : (x⁻¹^(n+1)-1)*a + (x⁻¹-1)*b=0) :
    (∑ i ∈ Finset.range (n+1), x^i)*a + x^n*b=0 := by
  have e : x^(n+1) * (x⁻¹^(n+1)-1) = 1-x^(n+1) := by
    rw [mul_sub,inv_pow,mul_inv_cancel₀ (pow_pos hx _).ne',mul_one]
  have f : x^(n+1)*(x⁻¹-1) = (1-x)*x^n := by
    rw [pow_succ]
    field_simp
  apply mul_left_cancel₀ (sub_ne_zero.mpr h1.ne')
  rw [mul_add,←mul_assoc,mul_neg_geom_sum,←e,←mul_assoc (1-x),←f,mul_zero]
  linear_combination x^(n+1)*h

variable {s t u w : Side} {j : Tag}

lemma balance_zero (h : Alternative s t u w j) (ha : direct s = 0) :
    balancePolynomial s t u j = 0 := by
  apply eq_of_infinite_eval_eq
  apply (Set.Ioo_infinite (show (0:ℚ)<1 from zero_lt_one)).mono
  intro x hx
  have he := slope_balance h ha (one_lt_inv_iff₀.mpr hx)
  simp only [inv_inv] at he
  change eval x _ = eval x _
  simp only [balancePolynomial,eval_add,eval_sub,eval_C,eval_pow,eval_X,
    eval_mul,eval_finsetSum,weight_eval,eval_zero]
  exact normalize_balance hx.1 hx.2 _ _ _ he

lemma at_infinity (h : Alternative s t u w j) (ha : direct s = 0) :
    headGap t j + (0:ℚ)^(direct t).card * labelGap s t j = 0 := by
  have e := congrArg (eval 0) (balance_zero h ha)
  have hp : Trunk.degree u ≠ 0 := by rw [h.degree_eq]; omega
  simp only [balancePolynomial,eval_add,eval_sub,eval_C,eval_pow,eval_X,
    eval_mul,eval_finsetSum,weight_zero,eval_zero,zero_pow hp,sub_zero,add_zero] at e
  rw [Finset.sum_range_succ'] at e
  simpa using e

lemma at_one (h : Alternative s t u w j) (ha : direct s = 0) :
    ((direct t).card+1:ℚ) * (headGap t j + (widths t).card - 1) +
      (labelGap s t j + (widths s).card) = 0 := by
  have e := congrArg (eval 1) (balance_zero h ha)
  simp only [balancePolynomial,eval_add,eval_sub,eval_C,eval_pow,eval_X,
    eval_mul,eval_finsetSum,weight_one,eval_zero,one_pow,one_mul] at e
  simpa using e

theorem replacement_gap (h : Alternative s t u w j) (ha : direct s = 0) :
    0 < (direct t).card ∧ headGap t j = 0 ∧ labelGap s t j < 0 := by
  have hp : 0 < ((widths s).card:ℚ) := Nat.cast_pos.mpr h.count_pos
  have hq : 1 ≤ ((widths t).card:ℚ) := by
    have he := Multiset.card_pos.mpr h.compare.right
    rw [zero_child_count,h.second,Multiset.card_zero,add_zero] at he
    exact_mod_cast he
  have hi := at_infinity h ha
  have e := at_one h ha
  have hn : (direct t).card ≠ 0 := by
    intro hz
    rw [hz,pow_zero] at hi
    rw [hz,Nat.cast_zero] at e
    linarith
  rw [zero_pow hn,zero_mul,add_zero] at hi
  refine ⟨Nat.pos_of_ne_zero hn,hi,?_⟩
  rw [hi,zero_add] at e
  have hnonneg := mul_nonneg (show 0 ≤ ((direct t).card+1:ℚ) by positivity) (sub_nonneg.mpr hq)
  linarith

end D7.State

