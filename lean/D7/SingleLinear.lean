import D7.SingleMonomial

/-! # Dividing the narrow comparison by the width of the sole child -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero RowRec

structure Narrow (s t u v : Trunk.Side) (j : Kind) : Prop extends Free s t u v where
  different : centreType t≠centreType v
  sole : band t={j}

def exchangeCoeff (t v : Trunk.Side) (j : Kind) :=
  (formalZ^leaves t-formalZ^leaves v)*formalZ^j.2

variable {s t u v : Trunk.Side} {j : Kind} {A : LabelField}

lemma Narrow.swap (e : Narrow s t u v j) : Narrow u v s t j :=
  ⟨e.toFree.symm,Ne.symm e.different,e.band_eq.symm.trans e.sole⟩

lemma Narrow.types (e : Narrow s t u v j) : degree t=1 ∧ degree v=1 := e.thin e.different

lemma Narrow.pos (e : Narrow s t u v j) : 0<j.1 :=
  band_pos (t:=t) (by rw [e.sole];simp)

lemma Narrow.upper (e : Narrow s t u v j) : (nearChange s t u v).natDegree≤j.1 :=
  e.near_degree (fun _ hk => by rw [e.sole,Multiset.mem_singleton] at hk;rw [hk])
    (by rw [e.types.1];exact e.pos) (by rw [e.types.2];exact e.pos)

lemma Narrow.ne (e : Narrow s t u v j) : exchangeCoeff t v j≠0 := by
  apply mul_ne_zero _ (pow_ne_zero _ (show formalZ≠0 from varY_ne ℚ))
  intro he
  have k := independent_powers ℚ (sub_eq_zero.mp he)
  exact e.different (Prod.ext (e.types.1.trans e.types.2.symm) k)

lemma Narrow.extra (e : Narrow s t u v j) :
    markChange t v*neighbourPoly (band t)=X^j.1*(X*C (exchangeCoeff t v j)) := by
  rw [e.sole,markChange,typePower,typePower,show (centreType t).1=1 from e.types.1,
    show (centreType v).1=1 from e.types.2,neighbourPoly,Multiset.map_singleton,
    Multiset.sum_singleton,exchangeCoeff,map_mul,map_sub,show (centreType t).2=leaves t from rfl,
    show (centreType v).2=leaves v from rfl]
  ring

lemma Narrow.divide (e : Narrow s t u v j) (ha : farChange t v=X^j.1*C A) :
    ∃ B : LabelField, nearChange s t u v=X^j.1*C B ∧
    weightsAt s (degree s)*C A + weightsAt s (degree s-1)*(C B+X*C (exchangeCoeff t v j))=0 := by
  have h := e.polynomial
  rw [markedChange,e.extra,ha] at h
  have dv : X^j.1 ∣ nearChange s t u v + X^j.1*(X*C (exchangeCoeff t v j)) := by
    apply (weights_unit s (degree s-1)).pow_left.dvd_of_dvd_mul_left
    rw [eq_neg_of_add_eq_zero_right h]
    exact ⟨-(weightsAt s (degree s)*C A),by ring⟩
  obtain ⟨B,hB⟩ := narrow_power e.upper ((dvd_add_left (dvd_mul_right _ _)).mp dv)
  refine ⟨B,hB,?_⟩
  rw [hB] at h
  apply mul_left_cancel₀ (pow_ne_zero j.1 (X_ne_zero (R:=LabelField)))
  rw [mul_zero]
  linear_combination h

end D7.Single
