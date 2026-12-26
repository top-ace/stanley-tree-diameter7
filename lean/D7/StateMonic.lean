import D7.StateRowLeading
import D7.StateDifferences
import Mathlib.Algebra.CharZero.Infinite

/-!
# The monic row invariant of a diameter-seven tree

Use nonzero rational points a = (ZT)⁻¹ and b = T⁻¹. Clearing the
known scalar at every row gives the two-variable difference product.
Infinite-set polynomial identity then allows prime-factor matching.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def atPair (z t : ℚ) : Bi →+* ℚ := eval₂RingHom (evalRingHom z) t

lemma delta_at (z t : ℚ) (p : Uni) :
    atPair z t (delta p) = eval (z*t) p - eval t p := by
  have h : (evalRingHom z).comp C = RingHom.id ℚ := by
    ext a
    exact eval_C
  rw [delta,_root_.map_sub]
  change eval₂ (evalRingHom z) t _ - eval₂ (evalRingHom z) t _ = _
  rw [eval₂_comp,eval₂_mul,eval₂_C,eval₂_X,eval₂_map,eval₂_map,h,eval₂_id,eval₂_id]
  have e : evalRingHom z X = z := eval_X
  rw [e]

lemma pair_ext {p q : Bi} (h : ∀ z t : ℚ, z ≠ 0 → t ≠ 0 → atPair z t p = atPair z t q) :
    p = q := by
  ext i : 2
  apply eq_of_infinite_eval_eq
  apply (Set.finite_singleton (0:ℚ)).infinite_compl.mono
  intro z hz
  have he : p.map (evalRingHom z) = q.map (evalRingHom z) := by
    apply eq_of_infinite_eval_eq
    apply (Set.finite_singleton (0:ℚ)).infinite_compl.mono
    intro t ht
    change eval t _ = eval t _
    rw [eval_map,eval_map]
    exact h z t hz ht
  change evalRingHom z _ = evalRingHom z _
  rw [←coeff_map,←coeff_map,he]

lemma residue_reciprocal {a : ℚ} (ha : a ≠ 0) (c : Row) :
    paddedResidue a c =
      a^c.card * paddedResidue 0 c * eval a⁻¹ (RowRec.monicRow c) := by
  have factor (i : ℕ) :
      padValue a i = a * padValue 0 i * (a⁻¹ - RowRec.reciprocal i) := by
    by_cases hi : i=0
    · simp [padValue,RowRec.reciprocal,hi,ha]
    have hn : (i:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hi
    simp only [padValue,hi,ite_false,RowRec.reciprocal]
    field_simp
    ring
  induction c using Multiset.induction_on with
  | empty => simp [paddedResidue,RowRec.monicRow]
  | cons i c ih =>
    have e (w : ℚ) : paddedResidue w (i ::ₘ c) = padValue w i * paddedResidue w c := by
      simp [paddedResidue]
    have u : RowRec.monicRow (i ::ₘ c) = (X-C (RowRec.reciprocal i))*RowRec.monicRow c := by
      simp [RowRec.monicRow]
    rw [e,e,ih,Multiset.card_cons,pow_succ,u,eval_mul,eval_sub,eval_X,eval_C,factor]
    ring

lemma row_delta {z t : ℚ} (hz : z ≠ 0) (ht : t ≠ 0) (c : Row) :
    rowValue (z*t)⁻¹ t⁻¹ z⁻¹ c =
      ((z*t)⁻¹)^c.card * paddedResidue 0 c * atPair z t (delta (RowRec.N c)) := by
  rw [rowValue,residue_reciprocal (inv_ne_zero (mul_ne_zero hz ht)),
    residue_reciprocal (inv_ne_zero ht),RowRec.N,delta_ignore,delta_at,inv_inv,inv_inv,
    mul_inv_rev,mul_pow]
  ring

lemma product_delta {z t : ℚ} (hz : z ≠ 0) (ht : t ≠ 0) (l : Multiset Row) :
    rowProduct (z*t)⁻¹ t⁻¹ z⁻¹ l =
      ((z*t)⁻¹)^l.sum.card * paddedResidue 0 l.sum *
      atPair z t (differences (l.map RowRec.N)) := by
  induction l using Multiset.induction_on with
  | empty => simp [rowProduct,paddedResidue,differences]
  | cons c l ih =>
    have h (p q : Row) :
        paddedResidue 0 (p+q) = paddedResidue 0 p * paddedResidue 0 q := by
      simp [paddedResidue]
    rw [rowProduct,Multiset.map_cons,Multiset.prod_cons,←rowProduct,ih,
      row_delta hz ht,Multiset.sum_cons,Multiset.card_add,pow_add,h,
      Multiset.map_cons,differences,differences,Multiset.map_cons,Multiset.prod_cons,
      _root_.map_mul]
    ring

lemma scale_nonzero (c : Row) : paddedResidue 0 c ≠ 0 := by
  apply Multiset.prod_ne_zero
  intro h
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp h
  by_cases e : i=0 <;> simp [padValue,e] at hi

theorem differences_eq {s t u w : Side} (m : Match s t u w) :
    differences ((rows s + rows t).map RowRec.N) =
      differences ((rows u + rows w).map RowRec.N) := by
  apply pair_ext
  intro z t' hz ht
  have h := rowProduct_eq m (z*t')⁻¹ t'⁻¹ z⁻¹ (inv_ne_zero hz) (by rw [mul_inv_rev,mul_comm])
  rw [product_delta hz ht,product_delta hz ht,equal_row_sum m] at h
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (mul_ne_zero hz ht)))
    (scale_nonzero _)) h

theorem monic_rows {s t u w : Side} (m : Match s t u w) :
    (rows s + rows t).map RowRec.N = (rows u + rows w).map RowRec.N :=
  rows_of_differences (all_rows_pos m.left m.right) (all_rows_pos m.left' m.right')
    (Associated.of_eq (differences_eq m))

end D7.State

