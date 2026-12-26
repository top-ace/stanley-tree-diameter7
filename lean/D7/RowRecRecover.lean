import D7.RowRecOrder

/-!
# Recovery from a single missing-constant side

The first moments are the aggregate label multisets in each size group.
When a size repeats they follow from G as well. The induction stops at
each group's own cardinality; for unequal sizes these are all below s.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {A B : Side} {z : ℕ → ℚ} {k : ℕ}

lemma jet_zero (k : ℕ) : jet k 0=0 := by
  ext n
  rw [jet_coeff,coeff_zero,coeff_zero,coeff_zero]

theorem read_column (same : profile A=profile B) (low : earlier z A B k)
    (range : (2≤k ∧ k<A.card) ∨ (k=1 ∧ ∃ p, 1<(profile A).count p))
    (eq : G (direction z) A=G (direction z) B) :
    ∀ p, change z A B k p=0 := by
  have hk : 0<k := by rcases range with h|h <;> omega
  have hc := G_column same hk low
  rw [eq,sub_self,zero_comp,jet_zero,mul_zero] at hc
  have hn : C ((-1:ℚ)^(k-1)) ≠ 0 :=
    C_eq_zero.not.mpr (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  apply column_injective (supported_change same low) _ ((mul_eq_zero.mp hc.symm).resolve_left hn)
  simpa only [profile,Multiset.card_map] using range

lemma all_columns (same : profile A=profile B) (eq : G (direction z) A=G (direction z) B)
    (first : ∀ p, change z A B 1 p=0) : earlier z A B A.card := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi hlt
    by_cases he : i=1
    · rw [he]; exact first
    · exact read_column same (fun j hj hj' => ih j hj' hj (hj'.trans hlt))
        (Or.inl ⟨by omega,hlt⟩) eq

def nonconstant (A : Side) : Prop := ∃ p ∈ profile A, ∃ q ∈ profile A, p≠q

lemma group_lt (diff : nonconstant A) (p : ℕ) : (profile A).count p < A.card := by
  have hc : (profile A).card=A.card := Multiset.card_map _ _
  rw [←hc]
  apply lt_of_le_of_ne (Multiset.count_le_card _ _)
  intro e
  obtain ⟨r,hr,s,hs,hne⟩ := diff
  exact hne (((Multiset.count_eq_card.mp e) r hr).symm.trans ((Multiset.count_eq_card.mp e) s hs))

lemma recover_values (same : profile A=profile B) (diff : nonconstant A)
    (eq : G (direction z) A=G (direction z) B) (first : ∀ p, change z A B 1 p=0)
    (p : ℕ) : values z A p=values z B p := by
  apply moments_determine
  · rw [values_card,values_card,same]
  · intro j hj hle
    rw [values_card] at hle
    exact sub_eq_zero.mp (all_columns same eq first j hj (hle.trans_lt (group_lt diff p)) p)

lemma form_sum (z : ℕ → ℚ) (W : Side) :
    form z W.sum = moment (W.map (form z)) 1 := by
  induction W using Multiset.induction_on with
  | empty => simp [form,moment]
  | cons c W ih =>
    rw [Multiset.map_cons,moment_cons,pow_one,←ih,Multiset.sum_cons]
    simp [form]

lemma first_from_labels (z : ℕ → ℚ) (same : ∀ p, (group A p).sum=(group B p).sum) :
    ∀ p, change z A B 1 p=0 := by
  intro p
  rw [change,values,values,←form_sum,←form_sum,same,sub_self]

lemma curve_at (r : ℚ) (c : Row) : eval r (form curve c)=form (fun i => r^i) c := by
  induction c using Multiset.induction_on with
  | empty => simp [form]
  | cons i c ih =>
    simp only [form,Multiset.map_cons,Multiset.sum_cons,eval_add,curve,eval_pow,eval_X] at ih ⊢
    rw [ih]

lemma full_curve_at (r : ℚ) (W : Side) :
    (full curve W).map (evalRingHom r) = full (fun i => r^i) W := by
  induction W using Multiset.induction_on with
  | empty => simp [full,product]
  | cons c W ih =>
    simp only [full,Multiset.map_cons,product_cons,Polynomial.map_mul,Polynomial.map_add,
      map_X,map_C] at ih ⊢
    rw [ih]
    rw [show evalRingHom r (form curve c) = form (fun i => r^i) c from curve_at r c]

/-- Recover the rows themselves from the multiset of rational values
along the one-parameter curve. A single pairing valid for all r is not
part of the input. -/
theorem separate_rows (eq : ∀ r : ℚ,
    A.map (form (fun i => r^i))=B.map (form (fun i => r^i))) : A=B := by
  apply Multiset.map_injective curve_injective
  apply product_injective
  change full curve A=full curve B
  ext1
  apply Finsupp.ext
  intro n
  apply Polynomial.funext
  intro r
  change evalRingHom r ((full curve A).coeff n)=evalRingHom r ((full curve B).coeff n)
  rw [←coeff_map,←coeff_map,full_curve_at,full_curve_at,full,full,eq]

lemma groups_injective (eq : ∀ p, group A p=group B p) : A=B := by
  apply Multiset.ext'
  intro c
  have h := congrArg (Multiset.count c) (eq c.card)
  simpa [group,Multiset.count_filter] using h

theorem recover_side (same : profile A=profile B) (diff : nonconstant A)
    (eq : ∀ z : ℕ → ℚ, G (direction z) A=G (direction z) B)
    (first : ∀ z : ℕ → ℚ, ∀ p, change z A B 1 p=0) : A=B := by
  apply groups_injective
  intro p
  apply separate_rows
  exact fun r => recover_values same diff (eq (fun i => r^i)) (first _) p

/-- Nonconstant sizes and grouped first moments suffice. -/
theorem nonconstant_side (same : profile A=profile B) (diff : nonconstant A)
    (eq : ∀ z : ℕ → ℚ, G (direction z) A=G (direction z) B)
    (labels : ∀ p, (group A p).sum=(group B p).sum) : A=B :=
  recover_side same diff eq (fun z => first_from_labels z labels)

/-- With a repeated size, the grouped first moments need not be supplied. -/
theorem repeated_side (same : profile A=profile B) (diff : nonconstant A)
    (repeatSize : ∃ p, 1<(profile A).count p)
    (eq : ∀ z : ℕ → ℚ, G (direction z) A=G (direction z) B) : A=B := by
  apply recover_side same diff eq
  intro z
  exact read_column same (fun _ h h' => by omega) (Or.inr ⟨rfl,repeatSize⟩) (eq z)

end D7.RowRec
