import D7.ZeroStar

/-!
# Forest reconstruction for a single star and for two specified centres

No factoring algorithm is needed. Clearing the common denominators turns
the unordered pair of rational functions into two polynomials whose sum
and product are determined. Evaluation at g = 0 splits off each numerator.
-/

noncomputable section
open Polynomial
namespace D7.Zero

lemma star_leading (d : ℕ) {M : Weights} (hm : 2 ≤ M.card) :
    (star d M).leadingCoeff = X^M.sum := by
  have h : (X * C (head d M)).natDegree < (P M).natDegree := by
    apply lt_of_le_of_lt (natDegree_mul_C_le _ _)
    rw [natDegree_X, P_degree]
    exact hm
  rw [star, leadingCoeff_add_of_degree_lt' (degree_lt_degree h), P_leading]

/-- Isolated vertices and the centre are determined. For a single edge
the only additional ambiguity is the exchange of its two ends. -/
theorem single_recover {d e : ℕ} {I J M N : Weights}
    (hd : 0 < d) (he : 0 < e) (hM : Positive M) (hN : Positive N)
    (hm : M ≠ 0) (hn : N ≠ 0)
    (pool : I + (d ::ₘ M) = J + (e ::ₘ N))
    (h : P I * star d M = P J * star e N) :
    I = J ∧ ((d = e ∧ M = N) ∨ (M = {e} ∧ N = {d})) := by
  obtain ⟨rfl,eq⟩ := isolate_separation (star_separated hd hM hm) (star_separated he hN hn) h
  have hp : d ::ₘ M = e ::ₘ N := add_left_cancel pool
  refine ⟨rfl,?_⟩
  rcases Multiset.cons_eq_cons.mp hp with hde|⟨ne,T,rfl,rfl⟩
  · exact .inl hde
  by_cases ht : T = 0
  · right
    simp [ht]
  have ht' : T.card ≠ 0 := mt Multiset.card_eq_zero.mp ht
  have k := congrArg leadingCoeff eq
  rw [star_leading _ (by rw [Multiset.card_cons]; omega),
      star_leading _ (by rw [Multiset.card_cons]; omega)] at k
  have hs := power_inj k
  rw [Multiset.sum_cons, Multiset.sum_cons] at hs
  exact (ne (add_right_cancel hs.symm)).elim

/-- Matching the denominators of a cross product recovers the opposite
leaf multiset. The numerator then distinguishes the centre weight. -/
lemma cross_recover {a c : ℕ} {M N U V : Weights} (hM : Positive M)
    (pool : M+N = U+V) (h : C (head a M)*P N = C (head c U)*P V) :
    a = c ∧ M = U ∧ N = V := by
  have e : head a M = head c U := by
    simpa only [eval_mul, eval_C, eval_P, mul_one] using congrArg (eval 0) h
  rw [← e] at h
  have hnv := P_injective (mul_left_cancel₀ (C_ne_zero.mpr (head_ne_zero a hM)) h)
  subst V
  have hmu : M = U := add_right_cancel pool
  subst U
  exact ⟨power_inj (mul_right_cancel₀ (Q_ne_zero hM) e),rfl,rfl⟩

/-- The sum of the centre weights suffices when the combined leaf
multiset is given. Neither side is required to have distinct weights. -/
theorem double_recover {a b c d : ℕ} {M N U V : Weights}
    (hM : Positive M) (pool : M+N = U+V)
    (heads : a+b = c+d) (h : double a b M N = double c d U V) :
    (a = c ∧ b = d ∧ M = U ∧ N = V) ∨ (a = d ∧ b = c ∧ M = V ∧ N = U) := by
  have hp : P M * P N = P U * P V := by rw [← P_add, ← P_add, pool]
  have hq : head a M * head b N = head c U * head d V := by
    rw [head_mul, head_mul, heads, pool]
  rw [double, double, hp, hq] at h
  have hs := sub_left_inj.mp (mul_left_cancel₀ X_ne_zero (add_left_cancel h))
  have ht : (C (head a M) * P N) * (C (head b N) * P M) =
      (C (head c U) * P V) * (C (head d V) * P U) := by
    calc
      _ = C (head a M * head b N) * (P M * P N) := by rw [map_mul]; ring
      _ = _ := by rw [hp, hq, map_mul]; ring
  rcases D7.Edges.pair_eq hs ht with ⟨e,_⟩|⟨e,_⟩
  · obtain ⟨rfl,rfl,rfl⟩ := cross_recover hM pool e
    exact .inl ⟨rfl,add_left_cancel heads,rfl,rfl⟩
  · rw [add_comm U] at pool
    obtain ⟨rfl,rfl,rfl⟩ := cross_recover hM pool e
    rw [add_comm c] at heads
    exact .inr ⟨rfl,add_left_cancel heads,rfl,rfl⟩

/-- Formulation with exactly the known vertex weights and the unordered
pair of centre weights from the branching rows. -/
theorem double_known_heads {a b c d : ℕ} {M N U V : Weights}
    (hM : Positive M)
    (pool : ({a,b} : Weights) + (M+N) = {c,d} + (U+V))
    (heads : ({a,b} : Weights) = {c,d}) (h : double a b M N = double c d U V) :
    (a = c ∧ b = d ∧ M = U ∧ N = V) ∨ (a = d ∧ b = c ∧ M = V ∧ N = U) := by
  rw [heads] at pool
  have hs : a+b = c+d := by simpa using congrArg Multiset.sum heads
  exact double_recover hM (add_left_cancel pool) hs h

end D7.Zero
