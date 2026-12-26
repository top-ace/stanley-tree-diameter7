import D7.ZeroRecovery

/-!
# A double star with a single leaf on one side

If the opposite side has at least two leaves, the top coefficient in g
identifies the two weights on the short side as an unordered pair.
The next calculation distinguishes them without an extra root test.
-/

noncomputable section
open Polynomial
namespace D7.Zero

lemma pair_powers {a b c d : ℕ} (h : (X : R)^a + X^b = X^c + X^d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  by_cases hac : a = c
  · subst c
    exact .inl ⟨rfl,power_inj (add_left_cancel h)⟩
  by_cases had : a = d
  · subst d
    rw [add_comm (X^c)] at h
    exact .inr ⟨rfl,power_inj (add_left_cancel h)⟩
  have e := congrArg (fun f : R => f.coeff a) h
  simp only [coeff_add, coeff_X_pow, ite_true, ite_eq_right hac, ite_eq_right had, add_zero] at e
  split at e <;> norm_num at e

def edge (a p : ℕ) : R := X^p + X^a - X^(a+p)

lemma edge_swap (a p : ℕ) : edge a p = edge p a := by
  rw [edge, edge, add_comm a, add_comm (X^p)]

lemma edge_ne (a p : ℕ) : edge a p ≠ 0 := by
  intro h
  have e := congrArg (eval 1) h
  simp [edge] at e

@[simp] lemma P_singleton (p : ℕ) : P {p} = factor p := by simp [P]

@[simp] lemma Q_singleton (p : ℕ) : Q {p} = 1 - X^p := by simp [Q]

lemma double_short (a b p : ℕ) (N : Weights) :
    double a b {p} N =
      (1 + X*C (edge a p)) * P N +
      X * C (head b N) * (factor p - C (head a {p})) := by
  simp only [double, P_singleton, factor, edge, head, Q_singleton, pow_add,
    map_sub, map_mul, map_one, map_add]
  ring

lemma linear_top {f : R} (hf : f ≠ 0) :
    (1 + X*C f).natDegree = 1 ∧ (1 + X*C f).leadingCoeff = f := by
  have h : (1 : B).natDegree < (X*C f).natDegree := by
    rw [natDegree_mul_C hf, natDegree_X, natDegree_one]
    decide
  rw [natDegree_add_eq_right_of_natDegree_lt h, natDegree_mul_C hf, natDegree_X,
      leadingCoeff_add_of_degree_lt (degree_lt_degree h)]
  simp

lemma short_leading (a b p : ℕ) {N : Weights} (hn : 2 ≤ N.card) :
    (double a b {p} N).leadingCoeff = edge a p * X^N.sum := by
  obtain ⟨deg,lc⟩ := linear_top (edge_ne a p)
  have hz : (1 + X*C (edge a p)) ≠ 0 := by
    intro e
    rw [e, natDegree_zero] at deg
    contradiction
  have small : (X * C (head b N) * (factor p - C (head a {p}))).natDegree <
      ((1 + X*C (edge a p))*P N).natDegree := by
    rw [natDegree_mul hz (P_ne_zero _), deg, P_degree]
    have h₁ := natDegree_mul_C_le (X : B) (head b N)
    have h₂ := natDegree_sub_le (factor p) (C (head a {p}))
    have hf : (factor p).natDegree = 1 := (linear_top (pow_ne_zero _ X_ne_zero)).1
    rw [hf, natDegree_C] at h₂
    rw [natDegree_X] at h₁
    exact lt_of_le_of_lt natDegree_mul_le (by omega)
  rw [double_short, leadingCoeff_add_of_degree_lt' (degree_lt_degree small),
      leadingCoeff_mul, lc, P_leading]

lemma short_unordered {a p c q s t : ℕ} (sum : a+p+s = c+q+t)
    (h : edge a p * X^s = edge c q * X^t) :
    (a = c ∧ p = q) ∨ (a = q ∧ p = c) := by
  rw [edge, edge, sub_mul, sub_mul, ← pow_add, ← pow_add, sum, sub_left_inj,
      add_mul, add_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add] at h
  rcases pair_powers h with ⟨_,_⟩|⟨_,_⟩ <;> omega

lemma short_orient {a c b p q : ℕ} {N : Weights} (hn : Positive N)
    (he : edge a p = edge c q) (h : double a b {p} N = double c b {q} N) : p = q := by
  rw [double_short, double_short, he] at h
  have ne : X * C (head b N) ≠ 0 := mul_ne_zero X_ne_zero (C_ne_zero.mpr (head_ne_zero b hn))
  have eq := mul_left_cancel₀ ne (add_left_cancel h)
  apply power_inj
  have h₁ := congrArg (fun f : B => f.coeff 1) eq
  simp only [factor, coeff_sub, coeff_add, coeff_X_mul, coeff_C] at h₁
  simpa using h₁

/-- The long side's centre weight is the only centre weight supplied. -/
theorem one_short_recover {a c b p q : ℕ} {N V : Weights} (hn : Positive N)
    (hs : 2 ≤ N.card)
    (pool : a ::ₘ p ::ₘ N = c ::ₘ q ::ₘ V)
    (h : double a b {p} N = double c b {q} V) : a = c ∧ p = q ∧ N = V := by
  have hc := congrArg Multiset.card pool
  simp only [Multiset.card_cons] at hc
  have sum : a+p+N.sum = c+q+V.sum := by
    simpa only [Multiset.sum_cons, add_assoc] using congrArg Multiset.sum pool
  have key := congrArg leadingCoeff h
  rw [short_leading _ _ _ hs, short_leading _ _ _ (by omega)] at key
  rcases short_unordered sum key with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨rfl,rfl,(Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp pool)⟩
  rw [Multiset.cons_swap p a] at pool
  have eq := (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp pool)
  subst V
  have hp := short_orient hn (edge_swap a p) h
  exact ⟨hp.symm,hp,rfl⟩

end D7.Zero
