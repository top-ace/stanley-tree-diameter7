import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The two consecutive missing coefficients in Section 22. Rolle's theorem
with multiplicities gives splitting for each derivative. A strict
Laguerre inequality away from the roots rules out a double derivative
zero there. The last statement accepts vector-valued differences.
-/

open Polynomial
namespace D7.Jets

theorem split_derivative {p : ℝ[X]} (hs : p.Splits) : (derivative p).Splits := by
  rw [splits_iff_card_roots] at hs ⊢
  have h := card_roots_le_derivative p
  have h' := card_roots' (derivative p)
  rw [natDegree_derivative] at h' ⊢
  omega

noncomputable def lag (p : ℝ[X]) (x : ℝ) : ℝ :=
  (eval x (derivative p))^2 - eval x p * eval x (derivative (derivative p))

lemma lag_factor (p : ℝ[X]) (a x : ℝ) :
    lag ((X - C a) * p) x = (eval x p)^2 + (x-a)^2 * lag p x := by
  simp [lag, derivative_mul]
  ring

noncomputable def product (c : ℝ) (s : Multiset ℝ) : ℝ[X] :=
  C c * (s.map fun a => X - C a).prod

lemma product_cons (c a : ℝ) (s : Multiset ℝ) :
    product c (a ::ₘ s) = (X - C a) * product c s := by
  simp [product, mul_left_comm]

lemma lag_nonneg (c x : ℝ) (s : Multiset ℝ) : 0 ≤ lag (product c s) x := by
  induction s using Multiset.induction_on with
  | empty => simp [lag, product]
  | cons a s ih =>
    rw [product_cons, lag_factor]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) ih)

lemma lag_strict (c x : ℝ) (s : Multiset ℝ) (hs : 0 < s.card)
    (hne : eval x (product c s) ≠ 0) : 0 < lag (product c s) x := by
  cases s using Multiset.induction_on with
  | empty => simp at hs
  | cons a s =>
    rw [product_cons, eval_mul] at hne
    rw [product_cons, lag_factor]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (right_ne_zero_of_mul hne))
      (mul_nonneg (sq_nonneg _) (lag_nonneg c x s))

theorem multiple {p : ℝ[X]} (hs : p.Splits) (hn : 0 < p.natDegree) {x : ℝ}
    (h1 : eval x (derivative p) = 0) (h2 : eval x (derivative (derivative p)) = 0) :
    eval x p = 0 := by
  by_contra h
  have he : p = product p.leadingCoeff p.roots := hs.eq_prod_roots
  have hc : 0 < p.roots.card := by rwa [← hs.natDegree_eq_card_roots]
  have h0 : 0 < lag p x := by
    conv_rhs => rw [he]
    apply lag_strict _ _ _ hc
    rwa [← he]
  simp [lag, h1, h2] at h0

theorem two_missing {p : ℝ[X]} (hs : p.Splits) (d : ℕ)
    (hn : d+2 ≤ p.natDegree) (h1 : p.coeff (d+1) = 0)
    (h2 : p.coeff (d+2) = 0) : p.coeff d = 0 := by
  induction d generalizing p with
  | zero =>
    rw [coeff_zero_eq_eval_zero]
    apply multiple hs (by omega)
    · rw [← coeff_zero_eq_eval_zero, coeff_derivative, h1, zero_mul]
    · rw [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_derivative, h2,
        zero_mul, zero_mul]
  | succ d ih =>
    have hh := ih (split_derivative hs) (by rw [natDegree_derivative]; omega)
      (by rw [coeff_derivative, h1, zero_mul])
      (by rw [coeff_derivative, h2, zero_mul])
    rw [coeff_derivative] at hh
    exact (mul_eq_zero.mp hh).resolve_right (by positivity)

theorem obstruction {V : Type*} [AddCommGroup V] [Module ℝ V]
    {p q : ℝ[X]} {f g : V} {d h : ℕ} (x : ℝ)
    (hd : 0 < d) (hl : d+2 < h) (hp : p.natDegree = d)
    (hq : d+2 ≤ q.natDegree) (hs : q.Splits) (hf : f ≠ 0)
    (hj : ∀ i : ℕ, 0 < i → i < h →
      (taylor x p).coeff i • f + (taylor x q).coeff i • g = 0) : False := by
  have hd' : (taylor x p).natDegree = d := by rw [natDegree_taylor, hp]
  have hc : (taylor x p).coeff d ≠ 0 := by
    rw [← hd', ← leadingCoeff, leadingCoeff_ne_zero]
    intro he
    rw [he, natDegree_zero] at hd'
    omega
  have hm := hj d hd (by omega)
  have hg : g ≠ 0 := by
    intro hg
    rw [hg, smul_zero, add_zero, smul_eq_zero] at hm
    exact hm.elim hc hf
  have vanish (i : ℕ) (hi : d < i) (hi' : i < h) : (taylor x q).coeff i = 0 := by
    have ht := hj i (by omega) hi'
    rw [coeff_eq_zero_of_natDegree_lt (hd'.trans_lt hi), zero_smul, zero_add,
      smul_eq_zero] at ht
    exact ht.resolve_right hg
  have hz := two_missing (hs.taylor x) d (by rwa [natDegree_taylor])
    (vanish _ (by omega) (by omega)) (vanish _ (by omega) hl)
  rw [hz, zero_smul, add_zero, smul_eq_zero] at hm
  exact hm.elim hc hf

end D7.Jets
