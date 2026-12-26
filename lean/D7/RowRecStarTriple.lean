import D7.RowRecStarOneSolved

/-!
# The untruncated factor cannot change first in order at least three

At one active width remove the factors common to all summands of
its column. The remaining power of the linear factor must divide the
truncated size product. A third power would give a simultaneous zero
of the first two derivatives of a split polynomial away from its roots.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {L M : Multiset ℕ} {p h : ℕ}

lemma star_lin_prime (p : ℕ) : Prime (lin p) := by
  rw [lin,show X+C (p:ℚ) = X-C (-(p:ℚ)) by rw [map_neg,sub_neg_eq_add]]
  exact prime_X_sub_C _

lemma divisor_from_column {D : Poly} {f : ℕ → ℚ} (hh : 0<h)
    (hf : supported M h f) (hp : f p≠0) (hd : base M ∣ D*column M h f) : lin p^h ∣ D := by
  have le : h ≤ M.count p := le_of_not_gt fun he => hp (hf p he)
  have hm := Multiset.count_pos.mp (hh.trans_le le)
  have h₁ := (dvd_mul_right (lin p^M.count p) (base (others M p))).trans
    (by rw [←base_split];exact hd : lin p^M.count p * base (others M p) ∣ D*column M h f)
  have h₂ := dvd_mul_of_dvd_right (remainder_dvd h f hm) D
  have h₃ := dvd_sub h₁ h₂
  rw [mul_sub,sub_sub_cancel,kernel,mul_left_comm (C _) (_^_),mul_left_comm D] at h₃
  have h₄ := (pow_dvd_pow (lin p)
    (show M.count p-h+h ≤ M.count p by omega)).trans h₃
  rw [pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ (star_lin_prime p).ne_zero)] at h₄
  apply (star_lin_prime p).pow_dvd_of_dvd_mul_right h _ h₄
  intro hq
  have k := at_root hq
  rw [eval_mul,eval_C] at k
  exact mul_ne_zero hp (others_nonzero _ _) k

lemma size_split_real (L : Multiset ℕ) :
    ((base L).map (Rat.castHom ℝ)).Splits := by
  have split : (base L).Splits := by
    rw [base_product]
    apply Splits.prod
    intro i _
    exact (Splits.of_natDegree_le_one (natDegree_X_add_C (i:ℚ)).le).pow _
  exact split.map _

lemma no_third_power (hl : 0<L.card) (pos : ∀ k ∈ L, 0<k) (p : ℕ) :
    ¬lin p^3 ∣ (base L).divX := by
  rintro ⟨R,hr⟩
  let φ := Rat.castHom ℝ
  have e : base L = lin p^3*(R*X)+C (eval 0 (base L)) := by
    rw [←mul_assoc,←hr,undiv,sub_add_cancel]
  have k := congrArg (Polynomial.map φ) e
  rw [lin,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,
    map_C,map_X,map_C] at k
  let a := -(φ (p:ℚ))
  have l : eval a (X+C (φ (p:ℚ)))=0 := by simp [a]
  have dn : 0<((base L).map φ).natDegree := by rw [natDegree_map,base_degree];exact hl
  have v : eval a ((base L).map φ)=0 := by
    apply D7.Jets.multiple (size_split_real L) dn
    · rw [k]
      simp [derivative_mul,derivative_pow,eval_mul,eval_pow,a]
    rw [k]
    simp [derivative_mul,derivative_pow,eval_mul,eval_pow,a]
  rw [k,eval_add,eval_mul,eval_pow,l,zero_pow (by decide : 3≠0),zero_mul,zero_add,eval_C] at v
  exact (map_ne_zero φ).mpr (base_at_zero pos) v

theorem long_column_zero {f : ℕ → ℚ} (hl : 0<L.card) (pos : ∀ k ∈ L, 0<k) (hh : 3≤h)
    (hf : supported M h f) (hd : base M ∣ (base L).divX*column M h f) :
    ∀ p, f p=0 := by
  intro p
  by_contra hp
  exact no_third_power hl pos p ((pow_dvd_pow _ hh).trans
    (divisor_from_column (by omega) hf hp hd))

end D7.RowRec
