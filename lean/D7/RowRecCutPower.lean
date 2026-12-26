import D7.RowRecTriPencil

/-!
# The first differing reciprocal direction

For two monic rows of degree p a difference of degree r means that
their power sums first change at p-r. The conversion includes the
power sum of order p and does not presuppose nonzero roots.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {a b : Row} {p d : ℕ}

lemma reversed_at (a : Row) (ha : a.card=p) (i : ℕ) (hi : i≤p) :
    (monicRow a).coeff (p-i)=(elementary (negativeRoots a)).coeff i := by
  have hc : (negativeRoots a).card=p := (Multiset.card_map _ _).trans ha
  have e := reverse_coeff (negativeRoots a) i (hi.trans hc.ge)
  rwa [negative_product,hc] at e

lemma reciprocal_before (ha : a.card=p) (hb : b.card=p)
    (bound : (monicRow a-monicRow b).natDegree+d≤p) :
    ∀ i, i<d → form (reciprocalPower i) a=form (reciprocalPower i) b := by
  have h : ∀ i, i<d → moment (negativeRoots a) i=moment (negativeRoots b) i := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro lt
      rcases eq_zero_or_pos i with rfl|hi
      · rw [neg_moment,neg_moment,show reciprocalPower 0=(fun _ => 1) by
          funext k; simp [reciprocalPower],form_const,form_const,ha,hb]
      have he := newton_first (L:=negativeRoots a) (M:=negativeRoots b) hi
        (fun j _ hj => ih j hj (hj.trans lt))
      rw [←reversed_at _ ha i (by omega),←reversed_at _ hb i (by omega),←coeff_sub,
        coeff_eq_zero_of_natDegree_lt (by omega),mul_zero] at he
      exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left
        (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  intro i hi
  have eq := h i hi
  rw [neg_moment,neg_moment] at eq
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) eq

lemma reciprocal_first (ha : a.card=p) (hb : b.card=p)
    (bound : (monicRow a-monicRow b).natDegree+d=p) (ne : monicRow a ≠ monicRow b) :
    form (reciprocalPower d) a≠form (reciprocalPower d) b := by
  intro same
  have h : ∀ i, 0 < i → i<d+1 → moment (negativeRoots a) i=moment (negativeRoots b) i := by
    intro i _ hi
    rw [neg_moment,neg_moment]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · rw [same]
    · rw [reciprocal_before ha hb bound.le i lt]
  have eq := newton_low h d (Nat.lt_succ_self _)
  rw [←reversed_at _ ha d (by omega),←reversed_at _ hb d (by omega),←sub_eq_zero,←coeff_sub,
    show p-d=(monicRow a-monicRow b).natDegree by omega] at eq
  exact mem_support_iff.mp (natDegree_mem_support_of_ne_zero (sub_ne_zero.mpr ne)) eq

lemma col_nonneg (a : Row) (i : ℕ) : 0≤col a i := Nat.cast_nonneg _

lemma same_sign_rows {x y : Row} {k : ℚ}
    (ha : a.card=p) (hb : b.card=p) (hk : 0≤k)
    (ax : ∀ i∈a, i∉x) (by' : ∀ i∈b, i∉y)
    (eq : ∀ i, col a i-col x i=k*(col b i-col y i)) : a=b := by
  rcases le_total k 1 with h|h
  · apply Multiset.eq_of_le_of_card_le _ (hb.trans ha.symm).le
    apply Multiset.le_iff_count.mpr
    intro i
    by_cases hi : i∈a
    · have he := eq i
      rw [col_zero (ax i hi),sub_zero] at he
      apply (Nat.cast_le (α:=ℚ)).mp
      change col a i ≤ col b i
      rw [he]
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (col_nonneg _ _)) hk).trans
        (mul_le_of_le_one_left (col_nonneg _ _) h)
    · rw [Multiset.count_eq_zero.mpr hi]
      exact Nat.zero_le _
  · symm
    apply Multiset.eq_of_le_of_card_le _ (ha.trans hb.symm).le
    apply Multiset.le_iff_count.mpr
    intro i
    by_cases hi : i∈b
    · have he := eq i
      rw [col_zero (by' i hi),sub_zero] at he
      apply (Nat.cast_le (α:=ℚ)).mp
      change col b i ≤ col a i
      exact (le_mul_of_one_le_left (col_nonneg _ _) h).trans
        (he.symm.le.trans (sub_le_self _ (col_nonneg _ _)))
    · rw [Multiset.count_eq_zero.mpr hi]
      exact Nat.zero_le _

lemma proportional_rows {x y : Row} {u v : ℚ}
    (ha : a.card=p) (hb : b.card=p) (hy : y.card=p) (hu : u≠0)
    (ax : ∀ i∈a, i∉x) (by' : ∀ i∈b, i∉y)
    (eq : ∀ i, u*(col a i-col x i)+v*(col b i-col y i)=0) : a=b ∨ a=y := by
  let k := -v/u
  have h (i : ℕ) : col a i-col x i=k*(col b i-col y i) := by
    unfold k
    field_simp
    linear_combination eq i
  rcases le_total 0 k with hk|hk
  · exact Or.inl (same_sign_rows ha hb hk ax by' h)
  · right
    apply same_sign_rows ha hy (neg_nonneg.mpr hk) ax
      (fun i hi h' => by' i h' hi)
    intro i
    rw [h]
    ring

end D7.RowRec
