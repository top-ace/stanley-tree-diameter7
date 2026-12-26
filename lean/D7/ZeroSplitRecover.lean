import D7.ZeroSplitData

/-!
# Recovery from a residual sum

The coefficient field is ℚ(Z), and Y is transcendental over it.
The centre term is polynomial in Y. Within each zero-child size the
coefficients lie in ℚ(Z), where the known curve reads the label counts.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

abbrev LabelField := RatY ℚ
abbrev JointField := RatY LabelField
def formalZ : LabelField := varY ℚ
def formalY : JointField := varY LabelField
def labelZ : JointField := constY formalZ
def formalA : JointField := tilt formalZ

lemma label_char_zero : CharZero LabelField := by
  constructor
  intro m n h
  apply Nat.cast_injective (R:=R)
  apply embedY_inj ℚ
  rw [map_natCast,map_natCast]
  exact h

lemma formalZ_ne : formalZ ≠ 1 := varY_ne_one ℚ

lemma label_injective : Function.Injective (labelSum formalZ) := by
  have e (c : Row) : labelSum formalZ c = embedY ℚ (RowRec.form RowRec.curve c) := by
    simp [formalZ, labelSum,RowRec.form,RowRec.curve,varY,map_multiset_sum,Function.comp_def]
  intro a b h
  rw [e,e] at h
  exact RowRec.curve_injective (embedY_inj ℚ h)

lemma label_lift (c : Row) : labelSum labelZ c = constY (labelSum formalZ c) := by
  simp [labelSum, labelZ, constY, map_multiset_sum]

def neighbourPoly (m : Multiset Kind) : Polynomial LabelField :=
  (m.map fun k => X^k.1 * C (formalZ^k.2)).sum

lemma neighbour_lift (s : Trunk.Side) :
    centreSum formalY labelZ s = embedY LabelField (neighbourPoly (neighbours s)) := by
  rw [centre_value]
  simp [typeValue,neighbourPoly,formalY,varY,labelZ,constY,map_multiset_sum]

def labelsAt (m : Multiset Kind) (d : ℕ) := (m.filter fun k => d=k.1).map Prod.snd

lemma coefficient_labels (m : Multiset Kind) (d : ℕ) :
    (neighbourPoly m).coeff d = labelSum formalZ (labelsAt m d) := by
  induction m using Multiset.induction_on with
  | empty => simp [neighbourPoly,labelSum,labelsAt]
  | cons k m ih =>
    rw [neighbourPoly,Multiset.map_cons,Multiset.sum_cons,coeff_add,← neighbourPoly,ih,
      coeff_mul_C,coeff_X_pow]
    by_cases h : d=k.1 <;> simp [labelsAt,labelSum,h]

lemma labels_count (m : Multiset Kind) (d h : ℕ) :
    (labelsAt m d).count h = m.count (d,h) := by
  induction m using Multiset.induction_on with
  | empty => simp [labelsAt]
  | cons k m ih =>
    obtain ⟨i,j⟩ := k
    rw [Multiset.count_cons]
    by_cases e : d=i
    · subst i
      simp [labelsAt] at ih ⊢
      rw [Multiset.count_cons,ih]
    simp [labelsAt,e] at ih ⊢
    exact ih

lemma neighbour_injective : Function.Injective neighbourPoly := by
  intro m n h
  apply Multiset.ext'
  rintro ⟨d,k⟩
  have e := congrArg (fun p : Polynomial LabelField => p.coeff d) h
  rw [coefficient_labels,coefficient_labels] at e
  rw [← labels_count,← labels_count,label_injective e]

def formalD (s : Trunk.Side) := residualSum formalY labelZ formalA s

lemma split_denominators {s u : Trunk.Side} (same : widths s = widths u)
    (h : formalD s = formalD u) :
    neighbourPoly (neighbours s) = neighbourPoly (neighbours u) ∧
    ∀ p ∈ (widths s).toFinset, labelSum formalZ (bucket s p) = labelSum formalZ (bucket u p) := by
  let S := (widths s).toFinset
  let c := fun p => labelSum formalZ (bucket s p) - labelSum formalZ (bucket u p)
  have pos : ∀ p ∈ S, 0<p := fun p hp => widths_positive s p (Multiset.mem_toFinset.mp hp)
  have hs : ∀ p ∈ widths s, p ∈ S := fun _ hp => Multiset.mem_toFinset.mpr hp
  have hu : ∀ p ∈ widths u, p ∈ S := by rw [← same]; exact hs
  rw [formalD,formalD,residualSum,residualSum,neighbour_lift,neighbour_lift,
    bucket_sum labelZ s S _ hs, bucket_sum labelZ u S _ hu] at h
  have e : embedY LabelField (neighbourPoly (neighbours s) - neighbourPoly (neighbours u)) =
      ∑ p ∈ S, gap (varY LabelField) (tilt formalZ) p * constY (c p) := by
    rw [map_sub]
    have k (p : ℕ) : constY (c p) = labelSum labelZ (bucket s p) - labelSum labelZ (bucket u p) := by
      rw [label_lift,label_lift]
      simp [c,constY]
    simp only [k,mul_sub,Finset.sum_sub_distrib,← show formalY=varY LabelField from rfl,
      ← show formalA=tilt formalZ from rfl]
    linear_combination h
  obtain ⟨he,hc⟩ := gap_unique c formalZ_ne pos e
  exact ⟨sub_eq_zero.mp he,fun p hp => sub_eq_zero.mp (hc p hp)⟩

theorem side_from_residual {s u : Trunk.Side} (same : widths s = widths u)
    (h : formalD s = formalD u) : SideData s u := by
  obtain ⟨a,b⟩ := split_denominators same h
  refine ⟨neighbour_injective a,?_⟩
  intro p
  by_cases hp : p ∈ widths s
  · exact label_injective (b p (Multiset.mem_toFinset.mpr hp))
  have hq : p ∉ widths u := same ▸ hp
  rw [bucket_empty hp,bucket_empty hq]

end D7.Zero
