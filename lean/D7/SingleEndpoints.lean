import D7.SingleLinear

/-! # The evaluations at zero and at the label variable -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero RowRec

variable {s t u v : Trunk.Side} {j : Kind} {A B : LabelField}

lemma tilt_zero : (formalZ-1)*(1+eval 0 (tiltPoly formalZ))= -1 := by
  have hz := sub_ne_zero.mpr formalZ_ne
  simp only [tiltPoly,eval_mul,eval_sub,eval_X,eval_C,zero_sub]
  field_simp
  ring

lemma Narrow.forced (e : Narrow s t u v j) (ha : farChange t v=X^j.1*C A) :
    degree s=1 ∧ A + exchangeCoeff t v j=0 ∧ nearChange s t u v≠0 := by
  obtain ⟨B,hB,h⟩ := e.divide ha
  have h₀ := congrArg (eval 0) h
  have h₁ := congrArg (eval formalZ) h
  have hz : formalZ≠0 := varY_ne _
  have hd : 0<degree s := centre_positive e.trees.left
  simp only [eval_add,eval_mul,eval_C,eval_zero,eval_X,weights_constant,zero_pow hd.ne',
    mul_zero,add_zero,one_mul,zero_mul] at h₀
  simp only [eval_add,eval_mul,eval_C,eval_zero,eval_X,weights_eval,one_mul] at h₁
  have d : degree s=1 := by
    by_contra f
    rw [zero_pow (by omega : degree s-1≠0),mul_zero,add_zero,one_mul] at h₀
    exact (mul_ne_zero hz e.ne) (by linear_combination h₁-h₀)
  rw [d,Nat.sub_self,pow_zero,mul_one] at h₀
  have k : (formalZ-1)*A-B=0 := by
    linear_combination (formalZ-1)*h₀ - B*tilt_zero
  have r : A + exchangeCoeff t v j=0 := by
    apply mul_left_cancel₀ hz
    rw [mul_zero]
    linear_combination h₁+k
  refine ⟨d,r,?_⟩
  rw [hB]
  refine mul_ne_zero (pow_ne_zero _ X_ne_zero) (C_ne_zero.mpr ?_)
  intro f
  rw [f,mul_zero,add_zero] at h₀
  exact e.ne (by linear_combination r-h₀)

lemma Narrow.far_term (e : Narrow s t u v j) :
    ∃ a : LabelField, farChange t v=X^j.1*C a := by
  obtain ⟨a,h⟩ := single_poly e.sole
  obtain ⟨b,k⟩ := single_poly e.swap.sole
  exact ⟨a-b,by rw [farChange,h,k,map_sub,mul_sub]⟩

lemma Narrow.path (e : Narrow s t u v j) : degree s=1 ∧ nearChange s t u v≠0 := by
  obtain ⟨_,h⟩ := e.far_term
  exact ⟨(e.forced h).1,(e.forced h).2.2⟩

lemma Narrow.empty (e : Narrow s t u v j) : zeroRows s=0 := by
  have h := e.room e.different
  rw [e.path.1,widths,Multiset.card_map] at h
  exact Multiset.card_eq_zero.mp (by omega)

end D7.Single
