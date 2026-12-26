import D7.ZeroSplitField

/-!
# Uniqueness for Hₚ against polynomial terms

Clearing denominators gives one equation in F[Y]. Its right side
has degree strictly less than the common denominator. Its coefficient
at the first changing index is a nonzero common scalar times that
change. The argument includes p = 1.
-/

noncomputable section
open Polynomial
namespace D7.Zero

variable {F : Type} [Field F] (z : F) (S : Finset ℕ) (c : ℕ → F)

def gapBase := ∏ p ∈ S, gapDen z p

def gapTerm (p : ℕ) : Polynomial F :=
  (C (c p) * (1+tiltPoly z) * gapBase z (S.erase p)) * X^p

def gapSum := ∑ p ∈ S, gapTerm z S c p

variable {S z}

lemma gap_base_ne (z : F) (pos : ∀ p ∈ S, 0 < p) : gapBase z S ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun p hp => den_ne z (pos p hp))

lemma gap_base_const (z : F) (pos : ∀ p ∈ S, 0 < p) : eval 0 (gapBase z S) = 1 := by
  rw [gapBase,eval_prod]
  exact Finset.prod_eq_one fun p hp => den_const z (pos p hp)

lemma gap_step (z : F) {p : ℕ} (hp : p ∈ S) :
    gapBase z (S.erase p) * gapDen z p = gapBase z S := Finset.prod_erase_mul _ _ hp

lemma gap_clear (z : F) (pos : ∀ p ∈ S, 0 < p) {p : ℕ} (hp : p ∈ S) :
    gap (varY F) (tilt z) p * constY (c p) * embedY F (gapBase z S) =
    embedY F (gapTerm z S c p) := by
  rw [gap_quotient z (pos p hp),constY,← gap_step z hp,map_mul (embedY F) _ (gapDen z p)]
  have h : embedY F (gapDen z p) ≠ 0 := embedY_ne (den_ne z (pos p hp))
  rw [gapTerm,gapNum]
  simp only [map_mul]
  field_simp

lemma gap_clear_sum (z : F) (pos : ∀ p ∈ S, 0 < p) {f : Polynomial F}
    (h : embedY F f = ∑ p ∈ S, gap (varY F) (tilt z) p * constY (c p)) :
    f * gapBase z S = gapSum z S c := by
  apply embedY_inj F
  rw [map_mul,h,Finset.sum_mul,gapSum,map_sum]
  exact Finset.sum_congr rfl (fun _ hp => gap_clear c z pos hp)

lemma gap_degree_step (hz : z ≠ 1) (pos : ∀ p ∈ S, 0 < p) {p : ℕ} (hp : p ∈ S) :
    (gapBase z S).natDegree = (gapBase z (S.erase p)).natDegree + (p+(1+p)) := by
  have h : ∀ j ∈ S.erase p, 0 < j := fun j hj => pos j (Finset.mem_erase.mp hj).2
  rw [← gap_step z hp,natDegree_mul (gap_base_ne z h) (den_ne z (pos p hp)),den_deg hz (pos p hp)]

lemma gap_degree (hz : z ≠ 1) (pos : ∀ p ∈ S, 0 < p) {p : ℕ} (hp : p ∈ S) :
    (gapTerm z S c p).natDegree < (gapBase z S).natDegree := by
  rw [gapTerm,gap_degree_step hz pos hp]
  have a := natDegree_add_le (1 : Polynomial F) (tiltPoly z)
  rw [natDegree_one,tilt_degree hz] at a
  have b := natDegree_C_mul_le (c p) (1+tiltPoly z)
  have d := natDegree_mul_le (p:=C (c p)*(1+tiltPoly z)) (q:=gapBase z (S.erase p))
  apply lt_of_le_of_lt natDegree_mul_le
  rw [natDegree_X_pow]
  have := pos p hp
  omega

lemma gap_polynomial_zero (hz : z ≠ 1) (pos : ∀ p ∈ S, 0 < p) {f : Polynomial F}
    (h : f * gapBase z S = gapSum z S c) : f = 0 := by
  by_cases hs : S.Nonempty
  · obtain ⟨p,hp⟩ := hs
    have deg := gap_degree c hz pos hp
    have d : (gapSum z S c).natDegree ≤ (gapBase z S).natDegree-1 :=
      natDegree_sum_le_of_forall_le _ _ fun i hi => by have := gap_degree c hz pos hi; omega
    by_contra ne
    rw [← h,natDegree_mul ne (gap_base_ne z pos)] at d
    omega
  rw [Finset.not_nonempty_iff_eq_empty.mp hs,gapBase,gapSum,Finset.prod_empty,Finset.sum_empty,
    mul_one] at h
  exact h

lemma gap_low (z : F) (pos : ∀ p ∈ S, 0 < p) {p : ℕ} :
    (gapTerm z S c p).coeff p = c p * (1 + eval 0 (tiltPoly z)) := by
  rw [gapTerm, coeff_mul_X_pow',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,
    eval_mul,eval_mul,eval_C,eval_add,eval_one,
    gap_base_const z (fun j hj => pos j (Finset.mem_erase.mp hj).2),mul_one]

lemma gap_coefficients_zero (hz : z ≠ 1) (pos : ∀ p ∈ S, 0 < p)
    (h : gapSum z S c = 0) : ∀ p ∈ S, c p = 0 := by
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro hp
    have he := congrArg (fun f : Polynomial F => f.coeff p) h
    simp only [gapSum,finsetSum_coeff,coeff_zero] at he
    rw [Finset.sum_eq_single_of_mem p hp, gap_low c z pos] at he
    · exact (mul_eq_zero.mp he).resolve_right (tilt_constant hz)
    intro j hj ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · rw [gapTerm,ih j lt hj,map_zero,zero_mul,zero_mul,zero_mul,coeff_zero]
    rw [gapTerm,coeff_mul_X_pow',ite_eq_right (not_le.mpr gt)]

/-- No nonzero polynomial lies in the span of the gaps, and the
coefficients of a vanishing linear combination vanish individually. -/
theorem gap_unique (hz : z ≠ 1) (pos : ∀ p ∈ S, 0 < p) {f : Polynomial F}
    (h : embedY F f = ∑ p ∈ S, gap (varY F) (tilt z) p * constY (c p)) :
    f = 0 ∧ ∀ p ∈ S, c p = 0 := by
  have he := gap_clear_sum c z pos h
  have hf := gap_polynomial_zero c hz pos he
  rw [hf,zero_mul] at he
  exact ⟨hf,gap_coefficients_zero c hz pos he.symm⟩

end D7.Zero
