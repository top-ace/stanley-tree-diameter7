import D7.ZeroFlipExclude

/-!
# No linear terminal factor divides the corrected factor

In slope coordinates the initial form of T + (1+D)^i is U+i.
The initial form of the corrected part is a nonzero multiple of U.
The positivity of the terminal labels excludes divisibility.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

def linearLabel (i : ℕ) := (X:Bi) + C ((1+X)^i)

lemma rotate_linear {i : ℕ} (hi : 0 < i) :
    ∃ f : Uni, eval 0 f ≠ 0 ∧ rotate (linearLabel i) = X * (C X + f.map C) := by
  obtain ⟨f,hf,h⟩ := order_difference hi
  have k := congrArg (fun p : Uni => p.map (C : ℚ →+* Uni)) hf
  simp only [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_neg,Polynomial.map_one,
    map_X,pow_one,Polynomial.map_mul] at k
  refine ⟨f,h,?_⟩
  rw [linearLabel,_root_.map_add,rotate_T,_root_.map_pow,_root_.map_add,
    _root_.map_one,_root_.map_pow,_root_.map_add,_root_.map_one,rotate_D,shiftedT]
  linear_combination k

lemma slope_linear_zero (f : Uni) : eval 0 (C X + f.map C) = X + C (eval 0 f) := by
  rw [eval_add,eval_C,←coeff_zero_eq_eval_zero,coeff_map,coeff_zero_eq_eval_zero]

lemma linear_not_passive {i : ℕ} (hi : 0 < i) {L : Multiset Row}
    (h : ∀ c ∈ L, validRow c) (hL : 0 < L.card) (a : Row) :
    ¬ linearLabel i ∣ passiveCode L a := by
  intro hd
  obtain ⟨f,hf,e⟩ := rotate_linear hi
  have he := _root_.map_dvd rotate hd
  rw [e,rotate_passive hL] at he
  have hu : eval 0 (C X + f.map C) ≠ 0 := by
    rw [slope_linear_zero]
    exact (monic_X_add_C _).ne_zero
  obtain ⟨g,hg⟩ := distinct_initial hu ((dvd_mul_left _ _).trans he)
  have k := congrArg (eval 0) hg
  rw [slope_passive_zero h,eval_mul,slope_linear_zero] at k
  have d := congrArg (eval (-(eval 0 f))) k
  rw [eval_mul,eval_pow,eval_neg,eval_one,eval_X,eval_mul,eval_add,eval_X,eval_C,
    neg_add_cancel,zero_mul] at d
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (neg_ne_zero.mpr hf) d

lemma linear_prime (i : ℕ) : Prime (linearLabel i) := by
  have e := prime_X_sub_C (-(1+X:Uni)^i)
  rw [_root_.map_neg,sub_neg_eq_add] at e
  exact e

lemma linear_member {i : ℕ} {a : Row}
    (hd : linearLabel i ∣ RowRec.product (powers a)) : i ∈ a := by
  have e : eval (-(1+X)^i) (RowRec.product (powers a)) = 0 := by
    obtain ⟨g,hg⟩ := hd
    rw [hg,linearLabel,eval_mul,eval_add,eval_X,eval_C,neg_add_cancel,zero_mul]
  rw [powers_eval] at e
  obtain ⟨j,hj,h⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp e)
  have k := congrArg (fun p : Uni => p.coeff 1) (neg_add_eq_zero.mp h)
  have eq : i=j := by simpa [coeff_one_add_X_pow] using k
  rwa [eq]

lemma labels_compare_passive {a b : Row} (ha : ∀ i ∈ a, 0 < i)
    {L : Multiset Row} (h : ∀ c ∈ L, validRow c) (hL : 0 < L.card)
    {f : Bi} {d : Row}
    (e : RowRec.product (powers a) * f = RowRec.product (powers b) * passiveCode L d) :
    a ≤ b := by
  induction a using Multiset.induction_on generalizing b with
  | empty => exact Multiset.zero_le _
  | cons i a ih =>
    have hp := linear_prime i
    have hd : linearLabel i ∣ RowRec.product (powers b) * passiveCode L d := by
      rw [←e,powers,Multiset.map_cons,RowRec.product_cons,mul_assoc]
      exact dvd_mul_right _ _
    have k := ha i (Multiset.mem_cons_self ..)
    have hm := linear_member ((hp.dvd_or_dvd hd).resolve_right (linear_not_passive k h hL d))
    obtain ⟨b',rfl⟩ := Multiset.exists_cons_of_mem hm
    simp only [powers,Multiset.map_cons,RowRec.product_cons,mul_assoc] at e
    exact Multiset.cons_le_cons i (ih (fun j hj => ha j (Multiset.mem_cons_of_mem hj))
      (mul_left_cancel₀ hp.ne_zero e))

end D7.Zero
