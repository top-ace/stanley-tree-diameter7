import D7.ZeroBasic

/-!
# Stars and isolated vertices

The usual Laurent-polynomial argument can be replaced by two rational
specializations. Inversion interchanges the two root tests up to a power
depending only on the number of leaves. It suffices to keep both tests
since an isolated vertex vanishes in both.
-/

noncomputable section
open Polynomial
namespace D7.Zero

lemma eval_Q_ne_zero {M : Weights} (hM : Positive M) {y : ℚ}
    (hy : y = 2 ∨ y = 2⁻¹) : eval y (Q M) ≠ 0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons p M ih =>
    have hp := hM p (Multiset.mem_cons_self p _)
    have hn : 1 - y^p ≠ 0 := by
      have ht : 1 < (2:ℚ)^p := one_lt_pow₀ (by norm_num) hp.ne'
      rcases hy with rfl|rfl
      · exact sub_ne_zero.mpr ht.ne
      rw [inv_pow]
      exact sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ ht).ne'
    rw [Q_cons, eval_mul, eval_sub, eval_one, eval_pow, eval_X]
    exact mul_ne_zero hn (ih (fun i hi => hM i (Multiset.mem_cons_of_mem hi)))

lemma reciprocal_factor {u v : ℚ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (1 - u⁻¹ * v) * (1 - v⁻¹) * u = (1 - u * v⁻¹) * (1 - v) := by
  field_simp
  ring

lemma reciprocal_product (r : ℕ) (M : Weights) :
    atRoot 2 r (P M) * eval 2⁻¹ (Q M) * ((2:ℚ)^r)^M.card =
      atRoot 2⁻¹ r (P M) * eval 2 (Q M) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons p M ih =>
    rw [P_cons, Q_cons, map_mul, map_mul, eval_mul, eval_mul, Multiset.card_cons, pow_succ,
        root_factor, root_factor]
    simp only [eval_sub, eval_one, eval_pow, eval_X, inv_pow, inv_inv]
    have hv := reciprocal_factor (u := (2:ℚ)^r) (v := 2^p) (by positivity) (by positivity)
    calc
      _ = (1 - ((2:ℚ)^r)⁻¹ * 2^p) * (1 - ((2:ℚ)^p)⁻¹) * 2^r *
            (atRoot 2 r (P M) * eval 2⁻¹ (Q M) * ((2:ℚ)^r)^M.card) := by ring
      _ = _ := by rw [ih, hv]; ring

lemma root_equation {r d : ℕ} {M : Weights} {y : ℚ} (h : atRoot y r (star d M) = 0) :
    atRoot y r (P M) = (y^r)⁻¹ * y^d * eval y (Q M) := by
  rw [star, map_add, map_mul] at h
  have hx : atRoot y r X = -(y^r)⁻¹ := atPoint_X _ _
  have hc : atRoot y r (C (head d M)) = y^d * eval y (Q M) := by
    rw [atRoot, atPoint_C, head, eval_mul, eval_pow, eval_X]
  rw [hx, hc] at h
  linear_combination h

lemma reciprocal_constraint {r d : ℕ} {M : Weights} (hM : Positive M)
    (h₁ : atRoot 2 r (star d M) = 0) (h₂ : atRoot 2⁻¹ r (star d M) = 0) :
    d * 2 + r * M.card = r * 2 := by
  have e := reciprocal_product r M
  rw [root_equation h₁, root_equation h₂, inv_pow, inv_pow, inv_inv] at e
  have hQ := eval_Q_ne_zero hM (.inl rfl)
  have hR := eval_Q_ne_zero hM (.inr rfl)
  have eq : ((2:ℚ)^r)⁻¹ * 2^d * (2^r)^M.card = 2^r * (2^d)⁻¹ := by
    apply mul_right_cancel₀ (mul_ne_zero hQ hR)
    linear_combination e
  apply (pow_right_strictMono₀ (by norm_num : (1:ℚ) < 2)).injective
  dsimp only
  rw [pow_add, pow_mul, pow_mul, pow_mul]
  field_simp at eq
  linear_combination eq

lemma one_leaf_test {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (r : ℕ) :
    atRoot 2 r (star d (p ::ₘ 0)) ≠ 0 := by
  intro h
  have e := root_equation h
  rw [P_cons, Q_cons, P_zero, Q_zero, mul_one, mul_one, root_factor] at e
  simp only [eval_sub, eval_one, eval_pow, eval_X] at e
  have hr : 1 ≤ (2:ℚ)^r := one_le_pow₀ (by norm_num)
  have ht : 1 < (2:ℚ)^p := one_lt_pow₀ (by norm_num) hp.ne'
  have hu : 1 < (2:ℚ)^d := one_lt_pow₀ (by norm_num) hd.ne'
  field_simp at e
  linarith [mul_pos (sub_pos.mpr hu) (sub_pos.mpr ht)]

/-- A nontrivial star has no isolated-vertex factor, even with repeated
leaf weights. The two tests also cover an isolated vertex of weight zero. -/
theorem star_separated {d : ℕ} {M : Weights} (hd : 0 < d) (hM : Positive M)
    (hne : M ≠ 0) : Separated (star d M) := by
  intro r
  by_cases h : M.card = 1
  · obtain ⟨p,rfl⟩ := Multiset.card_eq_one.mp h
    have hp := hM p (by simp)
    left
    simpa using one_leaf_test hp hd r
  by_contra! hh
  have he := reciprocal_constraint hM hh.1 hh.2
  have hm : M.card ≠ 0 := mt Multiset.card_eq_zero.mp hne
  have hr := Nat.mul_le_mul_left r (show 2 ≤ M.card by omega)
  omega

theorem star_not_dvd {d : ℕ} {M : Weights} (hd : 0 < d) (hM : Positive M)
    (hne : M ≠ 0) (r : ℕ) : ¬ factor r ∣ star d M := by
  rintro ⟨f,hf⟩
  have kill {y : ℚ} (hy : y = 2 ∨ y = 2⁻¹) : atRoot y r (star d M) = 0 := by
    rw [hf, map_mul, (factor_root_iff hy r r).mpr rfl, zero_mul]
  rcases star_separated hd hM hne r with h|h
  · exact h (kill (.inl rfl))
  · exact h (kill (.inr rfl))

/-- Homogeneous substitution at a root, after clearing all negative powers. -/
def cleared (r : ℕ) (M : Weights) : R := (M.map fun p => X^r - (X : R)^p).prod

lemma clear_product {K : Type*} [Field K] (j : R →+* K) (hj : j X ≠ 0)
    (r : ℕ) (M : Weights) :
    (j X^r)^M.card * eval₂ j (-(j X^r)⁻¹) (P M) = j (cleared r M) := by
  induction M using Multiset.induction_on with
  | empty => simp [cleared]
  | cons p M ih =>
    have e : j X^r * eval₂ j (-(j X^r)⁻¹) (factor p) = j (X^r-X^p) := by
      rw [factor, eval₂_add, eval₂_one, eval₂_mul, eval₂_X, eval₂_C, map_sub, map_pow, map_pow]
      field_simp
      ring
    have ec : cleared r (p ::ₘ M) = (X^r-X^p)*cleared r M := by simp [cleared]
    rw [ec, map_mul, ← e, ← ih, P_cons, eval₂_mul, Multiset.card_cons, pow_succ]
    ring

lemma clear_star {K : Type*} [Field K] (j : R →+* K) (hj : j X ≠ 0)
    (r d : ℕ) (M : Weights) :
    j X^r * (j X^r)^M.card * eval₂ j (-(j X^r)⁻¹) (star d M) =
      j (X^r * cleared r M - (X^r)^M.card * head d M) := by
  rw [star, eval₂_add, eval₂_mul, eval₂_X, eval₂_C, map_sub, map_mul, map_mul,
      map_pow, map_pow, map_pow, ← clear_product j hj]
  have e := mul_inv_cancel₀ (pow_ne_zero r hj)
  linear_combination -(j X^r)^M.card * j (head d M) * e

/-- The formal nonvanishing statement in any field containing ℚ[Y].
No choice of fraction-field representation is required. -/
theorem star_nonvanishing {K : Type*} [Field K] (j : R →+* K) (hj : Function.Injective j)
    {d : ℕ} {M : Weights} (hd : 0 < d) (hM : Positive M) (hne : M ≠ 0) (r : ℕ) :
    eval₂ j (-(j X^r)⁻¹) (star d M) ≠ 0 := by
  intro hz
  have hx : j X ≠ 0 := by rw [← map_zero j]; exact hj.ne X_ne_zero
  have e := clear_star j hx r d M
  rw [hz, mul_zero, ← map_zero j] at e
  have k := hj e
  have kill {y : ℚ} (hy : y = 2 ∨ y = 2⁻¹) : atRoot y r (star d M) = 0 := by
    have hn : y ≠ 0 := by rcases hy with rfl|rfl <;> norm_num
    have hx' : evalRingHom y X ≠ 0 := by simpa using hn
    have u := clear_star (evalRingHom y) hx' r d M
    rw [← k, map_zero] at u
    have v := (mul_eq_zero.mp u).resolve_left
      (mul_ne_zero (pow_ne_zero _ hx') (pow_ne_zero _ (pow_ne_zero _ hx')))
    simpa [atRoot, atPoint] using v
  rcases star_separated hd hM hne r with h|h
  · exact h (kill (.inl rfl))
  · exact h (kill (.inr rfl))

end D7.Zero
