import D7.SingleBound

/-! # Exact degrees of the two centre weights and of an exchanged mark -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero RowRec

lemma height_product (l : Multiset ℕ) (h : ∀ p∈l, 0<p) :
    (l.map (onPoly LabelField)).prod≠0 ∧
    (l.map (onPoly LabelField)).prod.natDegree=l.sum ∧
    (l.map (offPoly formalZ)).prod≠0 ∧
    (l.map (offPoly formalZ)).prod.natDegree=l.card+l.sum := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons p l ih =>
    have hp := h p (Multiset.mem_cons_self ..)
    obtain ⟨a,b,c,d⟩ := ih (fun q hq => h q (Multiset.mem_cons_of_mem hq))
    have f := on_ne LabelField hp
    have g := off_ne formalZ hp
    simp only [Multiset.map_cons,Multiset.prod_cons,natDegree_mul f a,natDegree_mul g c,b,d,
      on_deg hp,off_deg formalZ_ne,Multiset.sum_cons,Multiset.card_cons]
    exact ⟨mul_ne_zero f a,trivial,mul_ne_zero g c,by omega⟩

lemma weights_height (s : Trunk.Side) {d : ℕ} (h : (widths s).card≤d) :
    (weightsAt s d).natDegree=1+d+(widths s).sum := by
  obtain ⟨a,b,_,c⟩ := height_product (widths s) (widths_positive s)
  have k := tilt_ne formalZ_ne
  have e : (thirdWeight s d).natDegree=1+d+(widths s).sum := by
    rw [thirdWeight,onProduct,natDegree_mul (mul_ne_zero k (pow_ne_zero d X_ne_zero)) a,
      natDegree_mul k (pow_ne_zero d X_ne_zero),tilt_degree formalZ_ne,natDegree_X_pow,b]
  rw [weightsAt,natDegree_add_eq_right_of_natDegree_lt (by rw [e,offProduct,c];omega),e]

lemma kind_height (k : Kind) : (typePower formalZ k).natDegree=k.1 := by
  rw [typePower,natDegree_mul_C (pow_ne_zero _ (show formalZ≠0 from varY_ne _)),natDegree_X_pow]

variable {s t u v : Trunk.Side}

def largest (t v : Trunk.Side) := max (degree t) (degree v)

lemma mark_height (n : centreType t≠centreType v) :
    (markChange t v).natDegree=largest t v := by
  have e : (centreType t).1=degree t := rfl
  have f : (centreType v).1=degree v := rfl
  rw [markChange,largest]
  rcases lt_trichotomy (degree t) (degree v) with h|h|h
  · rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [kind_height,kind_height,e,f];exact h),
      kind_height,f,max_eq_right h.le]
  · have ne : (centreType t).2≠(centreType v).2 := fun he => n (Prod.ext h he)
    have q : formalZ^(centreType t).2-formalZ^(centreType v).2≠0 :=
      sub_ne_zero.mpr ((independent_powers ℚ).ne ne)
    rw [typePower,typePower,e,f,h,←mul_sub,←map_sub,natDegree_mul_C q,natDegree_X_pow,max_self]
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [kind_height,kind_height,e,f];exact h),
    kind_height,e,max_eq_left h.le]

lemma Prepared.room (p : Prepared s t u v) (n : centreType t≠centreType v) :
    (widths s).card < degree s := by
  have a : centreType v∈front s t := by rw [p.front_eq];exact Multiset.mem_cons_self ..
  have e := (Multiset.mem_cons.mp a).resolve_left (Ne.symm n)
  have k := Multiset.card_pos.mpr (Multiset.ne_zero_iff_exists_mem.mpr ⟨_,e⟩)
  rw [degree_parts,widths,Multiset.card_map]
  omega

end D7.Single
