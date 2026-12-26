import D7.ZeroFlipRead

/-!
# Recovering all zero rows at two zero centres with positive children

The competing tree need not be known to have positive children on both
sides. Detection of the vanishing correction is enough. All evidence
comes from the original cut-table comparison.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

lemma crest_not_linear {c : Row} (hc : validRow c) (l : Multiset Uni) :
    ¬ crest c ∣ RowRec.product l := by
  have hp := (crest_irreducible hc).prime
  have hd := (crest_monic c).2
  have hs := hc.1
  induction l using Multiset.induction_on with
  | empty => simpa [RowRec.product] using hp.not_dvd_one
  | cons b l ih =>
    rw [RowRec.product_cons]
    intro e
    have h := (hp.dvd_or_dvd e).resolve_right ih
    have hl := natDegree_le_of_dvd h (monic_X_add_C b).ne_zero
    rw [natDegree_X_add_C] at hl
    omega

lemma crest_compare_linear {l k : Multiset Row} (a b : Multiset Uni)
    (hl : ∀ c ∈ l, validRow c) (hk : ∀ c ∈ k, validRow c)
    (he : crests l * RowRec.product a = crests k * RowRec.product b) : l ≤ k := by
  induction l using Multiset.induction_on generalizing k with
  | empty => exact Multiset.zero_le _
  | cons c l ih =>
    have h := hl c (Multiset.mem_cons_self _ _)
    have p := (crest_irreducible h).prime
    have hd : crest c ∣ crests k * RowRec.product b := by
      rw [←he,crests,Multiset.map_cons,Multiset.prod_cons,mul_assoc]
      exact dvd_mul_right _ _
    have hm := crest_hit h hk ((p.dvd_or_dvd hd).resolve_right (crest_not_linear h _))
    obtain ⟨k',rfl⟩ := Multiset.exists_cons_of_mem hm
    simp only [crests,Multiset.map_cons,Multiset.prod_cons,mul_assoc] at he
    exact Multiset.cons_le_cons c (ih (fun i hi => hl i (Multiset.mem_cons_of_mem hi))
      (fun i hi => hk i (Multiset.mem_cons_of_mem hi)) (mul_left_cancel₀ p.ne_zero he))

variable {s t u v : Trunk.Side}

theorem clean_zero_rows (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (h : 2 ≤ countBright s t) (hp : CleanPair s t) :
    zeroRows s + zeroRows t = zeroRows u + zeroRows v := by
  have H := clean_code m e h hp
  unfold codeTerms at H
  exact le_antisymm (crest_compare_linear _ _ (valid_joint s t) (valid_joint u v) H)
    (crest_compare_linear _ _ (valid_joint u v) (valid_joint s t) H.symm)

theorem double_mixed_rows (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (hs : positive s ≠ 0) (ht : positive t ≠ 0) :
    zeroRows s + zeroRows t = zeroRows u + zeroRows v := by
  have ks := Multiset.card_pos.mpr hs
  have kt := Multiset.card_pos.mpr ht
  exact clean_zero_rows m e (by unfold countBright;omega) ⟨clean_lit hs,clean_lit ht⟩

theorem mixed_zero_rows (m : Trunk.Match s t u v) (n : nu s t = 2)
    (hs : positive s ≠ 0) (ht : positive t ≠ 0) :
    zeroRows s + zeroRows t = zeroRows u + zeroRows v := by
  rcases align_from_double m n with e|e
  · exact double_mixed_rows m e hs ht
  rw [add_comm (zeroRows u)]
  exact double_mixed_rows (exchange_right m) e hs ht

theorem mixed_combined (m : Trunk.Match s t u v) (n : nu s t = 2)
    (hs : positive s ≠ 0) (ht : positive t ≠ 0) : Combined s t u v := by
  intro p
  rw [mixed_zero_rows m n hs ht]

end D7.Zero
