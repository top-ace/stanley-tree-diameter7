import D7.RowRecChoose

/-!
# Faithfulness of the residue operator

All repeated ordered selections at the first surviving exponent have
exactly the same input multiset. Their common rational coefficient is
multiplied by a strictly positive integer, so it cannot cancel.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec

def mono (i : Expo) : Laurent := AddMonoidAlgebra.single i 1

lemma mono_zero : mono 0=1 := AddMonoidAlgebra.one_def.symm

lemma mono_mul (i j : Expo) : mono i*mono j=mono (i+j) := by
  rw [mono,mono,AddMonoidAlgebra.single_mul_single,one_mul]; rfl

lemma mono_prod {I : Type} (s : Finset I) (f : I → Expo) :
    ∏ i∈s, mono (f i)=mono (∑ i∈s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty,mono_zero]
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,mono_mul]

def laurentPoint : UnitsAt Laurent where
  w := fun i => mono (unitVec i)
  b := fun i => mono (-unitVec i)
  unit := fun i => by rw [mono_mul,add_neg_cancel,mono_zero]

lemma ratios_low {R : Type} [CommRing R] (P : UnitsAt R) (i : ℕ) (hi : i<2) : ratios P i=0 :=
  ite_eq_right (not_le.mpr hi)

lemma denom_low {R : Type} [CommRing R] (P : UnitsAt R) (i : ℕ) (hi : i<2) : denom P i=0 :=
  ite_eq_right (not_le.mpr hi)

lemma mon_ratio (i : ℕ) (hi : 2 ≤ i) : ratios laurentPoint i=mono (stepVec i) := by
  rw [ratios,ite_eq_left hi,stepVec,sub_eq_add_neg]
  exact mono_mul _ _

lemma mon_metric (i j : ℕ) (hi : 2 ≤ i) (hj : 2≤j) :
    metric laurentPoint i j=mono (-unitVec i + -unitVec j + unitVec (i+j)) := by
  simp only [metric,denom,ite_eq_left hi,ite_eq_left hj,laurentPoint,mono_mul]

variable {S : Finset ℕ} {n : ℕ}

lemma mon_sample (a : Selection (large S) n) :
    sample (metric laurentPoint) (ratios laurentPoint) a=mono (output a) := by
  have eq (k : Fin n) : ratios laurentPoint (a.2.2 k).val=mono (stepVec (a.2.2 k).val) :=
    mon_ratio _ (Finset.mem_filter.mp (a.2.2 k).property).2
  have tail : score (tailBag a.2.2)=∑ i, stepVec (a.2.2 i).val := by
    rw [score,tailBag,Multiset.map_coe,List.map_ofFn,Multiset.sum_coe,List.sum_ofFn]
    rfl
  rw [sample,mon_metric _ _ (Finset.mem_filter.mp a.1.property).2
    (Finset.mem_filter.mp a.2.1.property).2]
  simp only [eq,mono_prod,mono_mul,output,word,score_cons,tail]
  congr 1
  unfold stepVec correctionVec
  abel

def leadingRead (W : Side) (S : Finset ℕ) (n : ℕ) :=
  contraction (metric laurentPoint) W S (ratios laurentPoint) n

lemma leading_expand {W : Side} (hw : Covers W S) (n : ℕ) :
    leadingRead W S n=∑ a : Selection (large S) n,
      AddMonoidAlgebra.single (output a) (table W (word a)) := by
  rw [leadingRead,contraction_words _ _ (ratios_low _) _ _ hw]
  · apply Finset.sum_congr rfl
    intro a _
    rw [mon_sample,mono]
    change AddMonoidAlgebra.single _ 1*AddMonoidAlgebra.single 0 (table W (word a))=_
    rw [AddMonoidAlgebra.single_mul_single,add_zero,one_mul]
  · intro i j hi
    rw [metric,denom_low _ _ hi,zero_mul,zero_mul]
  · intro i j hj
    rw [metric,denom_low _ _ hj,mul_zero,zero_mul]

lemma no_cancellation (S : Finset ℕ) (n : ℕ) (f : Row → ℚ)
    (zero : (∑ a : Selection (large S) n, AddMonoidAlgebra.single (output a) (f (word a)) :
      Laurent)=0) (c : Row) (len : c.card=n+2) (cover : ∀ i∈c, i∈large S) : f c=0 := by
  by_contra ne
  obtain ⟨a,ha,unique⟩ := preferred S n f ⟨c,len,cover,ne⟩
  let T := Finset.univ.filter fun b : Selection (large S) n => output b=output a ∧ f (word b)≠0
  have ht : a∈T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,ha⟩
  have hz := congrArg (fun x : Laurent => x.coeff (output a)) zero
  rw [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply] at hz
  change ∑ b : Selection (large S) n, (AddMonoidAlgebra.single (output b) (f (word b)) :
      Laurent).coeff (output a)=0 at hz
  have h : ∑ _b ∈ T, f (word a) = (0:ℚ) := by
    rw [←hz]
    unfold T
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
    by_cases he : output b=output a
    · by_cases hb : f (word b)=0
      · simp [he,hb]
      · rw [ite_eq_left ⟨he,hb⟩,ite_eq_left he,unique b hb he.symm]
    · simp [he]
  rw [Finset.sum_const,nsmul_eq_mul] at h
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨a,ht⟩).ne') ha h

def TopAgreement (W U : Side) (S : Finset ℕ) (n : ℕ) : Prop :=
  ∀ c : Row, c.card=n+2 → (∀ i∈c, i∈large S) → table W c=table U c

theorem leading_injective {W U : Side} (hw : Covers W S) (hu : Covers U S)
    (eq : leadingRead W S n=leadingRead U S n) : TopAgreement W U S n := by
  rw [leading_expand hw,leading_expand hu,←sub_eq_zero,←Finset.sum_sub_distrib] at eq
  simp only [←AddMonoidAlgebra.single_sub] at eq
  intro c len mem
  exact sub_eq_zero.mp (no_cancellation S n (fun J => table W J-table U J) eq c len mem)

end D7.RowRec
