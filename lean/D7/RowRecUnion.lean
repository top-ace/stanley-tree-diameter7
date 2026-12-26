import D7.RowRecEqual

/-!
# A known union of rows, including the all-single profile

Here the combined untransformed product is known exactly. In particular
the argument does not need a repeated size or even distinct sizes.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {A B U V : Side} {z : ℕ → ℚ} {j l : ℕ}

lemma actual_lead_ne (same : profile A=profile U) (first : First z A U j) :
    column (profile A) j (entries z A U j) ≠ 0 := by
  obtain ⟨hj,low,p,hp⟩ := first
  intro h
  exact mul_ne_zero (scalar_ne hj) hp (column_zero hj (entries_support same low) h p)

lemma proper_difference {P U : Poly} (hp : eval 0 P ≠ 0) (hu : U≠0)
    (less : U.natDegree < P.natDegree) :
    C (eval 0 P)*U-C (eval 0 U)*P ≠ 0 := by
  intro h
  have h₀ := eq_zero_of_dvd_of_natDegree_lt
    (show P ∣ C (eval 0 P)*U by rw [sub_eq_zero.mp h]; exact dvd_mul_left _ _)
    ((natDegree_C_mul_le _ _).trans_lt less)
  exact mul_ne_zero (C_eq_zero.not.mpr hp) hu h₀

lemma union_contradiction (hU : profile A=profile U) (hV : profile A=profile V)
    (pool : A+B=U+V) (pos : ∀ p ∈ profile A, 0<p)
    (eq : G labels A*G labels B=G labels U*G labels V)
    (hj : First z A U j) (hl : First z A V l) : False := by
  have hu := jet_before hU hj.2.1
  have hv := jet_before hV hl.2.1
  have hP := (base_monic (profile A)).ne_zero
  have hb := before_identity z A B U V
  rw [pool,sub_self,zero_add] at hb
  have hs : Before (j+l) (sumChange z A B U V) := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro lt
      have h := congrArg (jet i) hb
      have low : Before i (sumChange z A B U V) := fun k hk => ih k hk (hk.trans lt)
      rw [jet_start low,jet_base,jet_mul_lt hu hv lt] at h
      exact (mul_eq_zero.mp h).resolve_left hP
  have he : trim z (input z A)*trim z (sumChange z A B U V) =
      trim z (input z A-input z U)*trim z (input z A-input z V) := by
    rw [sumChange,trim_sub,trim_add,trim_add,trim_sub,trim_sub]
    linear_combination trim_product z eq
  have a := congrArg (jet (j+l)) he
  have b := congrArg (jet (j+l)) hb
  rw [jet_start (trim_before z hs),trim_base,trim_first z hs,
    jet_mul_eq (trim_before z hu) (trim_before z hv),trim_first z hu,trim_first z hv,
    normalized_jet hU hj.1 hj.2.1,normalized_jet hV hl.1 hl.2.1] at a
  rw [jet_start hs,jet_base,jet_mul_eq hu hv,normalized_jet hU hj.1 hj.2.1,
    normalized_jet hV hl.1 hl.2.1] at b
  have len : 0 < (profile A).card := by
    obtain ⟨p,hp⟩ := hj.2.2
    have hi : j ≤ (profile A).count p := le_of_not_gt (fun h => hp (short_change hU hj.2.1 h))
    exact hj.1.trans_le (hi.trans (Multiset.count_le_card _ _))
  have hz := base_at_zero pos
  exact mul_ne_zero
    (proper_difference hz (actual_lead_ne hU hj) (column_strict len hj.1 (entries_support hU hj.2.1)))
    (proper_difference hz (actual_lead_ne hV hl) (column_strict len hl.1 (entries_support hV hl.2.1)))
    (cross_factor a b)

theorem known_union (hU : profile A=profile U) (hV : profile A=profile V)
    (pool : A+B=U+V) (pos : ∀ p ∈ profile A, 0<p)
    (eq : G labels A*G labels B=G labels U*G labels V) :
    (A=U ∧ B=V) ∨ (A=V ∧ B=U) := by
  by_cases hu : A=U
  · rw [hu] at pool
    exact Or.inl ⟨hu,add_left_cancel pool⟩
  by_cases hv : A=V
  · rw [hv,add_comm U V] at pool
    exact Or.inr ⟨hv,add_left_cancel pool⟩
  obtain ⟨z,h₁,h₂⟩ := curve_detects hu hv
  obtain ⟨_,hj⟩ := input_diff hU h₁
  obtain ⟨_,hl⟩ := input_diff hV h₂
  exact False.elim (union_contradiction hU hV pool pos eq hj hl)

/-- The singleton and repeated-size cases together. -/
theorem equal_nonconstant (hB : profile A=profile B) (hU : profile A=profile U)
    (hV : profile A=profile V) (pos : ∀ p ∈ profile A, 0<p)
    (non : nonconstant A)
    (singleton : ∀ p, (profile A).count p=1 → group (A+B) p=group (U+V) p)
    (eq : G labels A*G labels B=G labels U*G labels V) :
    (A=U ∧ B=V) ∨ (A=V ∧ B=U) := by
  by_cases h : ∃ p, 1<(profile A).count p
  · exact equal_profiles hB hU hV pos non h singleton eq
  apply known_union hU hV _ pos eq
  apply groups_injective
  intro p
  have hl : (profile A).count p ≤ 1 := le_of_not_gt (fun hp => h ⟨p,hp⟩)
  rcases eq_or_lt_of_le hl with he|he
  · exact singleton p he
  · have hp : (profile A).count p=0 := by omega
    have h₁ : (group (A+B) p).card=0 := by
      rw [group_card,profile_add,←hB,Multiset.count_add,hp]
    have h₂ : (group (U+V) p).card=0 := by
      rw [group_card,profile_add,←hU,←hV,Multiset.count_add,hp]
    rw [Multiset.card_eq_zero.mp h₁,Multiset.card_eq_zero.mp h₂]

end D7.RowRec
