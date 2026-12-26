import D7.StateBalance

/-!
# A single polynomial obstruction to a replacement

Set X = 1/y in the normalized slope relation. Subtract the known
terminal totals and the marked zero weights. The two remaining
power sums record only the numbers of zero children of each size.
The evaluations at X = 0 and X = 1 suffice.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {s t u w : Side} {j : Tag} {y : ℚ}

lemma weight_balance (h : Alternative s t u w j) (x : ℚ) :
    weightSeries x (widths s) + weightSeries x (widths t) =
      x^Trunk.degree u + weightSeries x (widths w) := by
  have e := congrArg (weightSeries x) h.widths_eq
  simpa [weightSeries] using e

lemma mark_balance (h : Alternative s t u w j) (x : ℚ) :
    markedSeries x (widths s) + markedSeries x (widths t) =
      (Trunk.degree u:ℚ)*x^Trunk.degree u + markedSeries x (widths w) := by
  have e := congrArg (markedSeries x) h.widths_eq
  simpa [markedSeries] using e

def labelGap (s t : Side) (j : Tag) : ℚ :=
  (Trunk.leaves s:ℚ) + (direct t).sum - j.2.sum

def headGap (t : Side) (j : Tag) : ℚ := (Trunk.leaves t:ℚ) - j.1

lemma slope_balance (h : Alternative s t u w j) (ha : direct s = 0) (hy : 1 < y) :
    (y^((direct t).card+1) - 1) *
        (headGap t j + weightSeries y⁻¹ (widths t) - y⁻¹^Trunk.degree u) +
      (y-1)*(labelGap s t j + weightSeries y⁻¹ (widths s)) = 0 := by
  have e := (comparison_slopes h hy).2
  have a := congrArg (Nat.cast (R:=ℚ)) h.terminal_sum
  have b := congrArg (Nat.cast (R:=ℚ)) h.labels
  have c := congrArg (Nat.cast (R:=ℚ)) h.degree_eq
  simp only [ha,Multiset.sum_zero,Nat.cast_add,Nat.cast_zero,Nat.cast_one] at a b c
  simp only [regularSlope,rivalSlope,h.size,ha,Multiset.card_zero,Multiset.sum_zero,
    Nat.cast_zero,zero_add,pow_one] at e
  unfold headGap labelGap
  linear_combination e - a - b - mark_balance h y⁻¹ - weight_balance h y⁻¹ - (y⁻¹^Trunk.degree u)*c

def weightPolynomial (l : Row) : ℚ[X] := (l.map fun d => X^d).sum

lemma weight_eval (l : Row) (x : ℚ) : eval x (weightPolynomial l) = weightSeries x l := by
  induction l using Multiset.induction_on with
  | empty => simp [weightPolynomial,weightSeries]
  | cons d l ih =>
    rw [weightPolynomial,Multiset.map_cons,Multiset.sum_cons,eval_add,eval_pow,eval_X,
      ←weightPolynomial,ih]
    simp [weightSeries]

lemma weight_one (l : Row) : eval 1 (weightPolynomial l) = l.card := by
  simp [weight_eval,weightSeries,Multiset.map_const']

lemma weight_zero (s : Side) : eval 0 (weightPolynomial (widths s)) = 0 := by
  rw [weight_eval,weightSeries]
  apply Multiset.sum_eq_zero
  intro a ha
  obtain ⟨d,hd,rfl⟩ := Multiset.mem_map.mp ha
  exact zero_pow (widths_positive s d hd).ne'

def balancePolynomial (s t u : Side) (j : Tag) : ℚ[X] :=
  (∑ i ∈ Finset.range ((direct t).card+1), X^i) *
    (C (headGap t j) + weightPolynomial (widths t) - X^Trunk.degree u) +
  X^(direct t).card * (C (labelGap s t j) + weightPolynomial (widths s))

end D7.State

