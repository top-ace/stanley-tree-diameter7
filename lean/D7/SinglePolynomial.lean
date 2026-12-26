import D7.SingleLimit

/-! # A polynomial equation for the position of the lit centre -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero RowRec

abbrev RecordPoly := Polynomial LabelField
def edgeIndex (a : Kind × ℕ) : Kind := (a.1.1,a.1.2+a.2)
def edgePoly (T : TypedTable) := neighbourPoly (T.map edgeIndex)

def farChange (t v : Trunk.Side) := edgePoly (sideTable t)-edgePoly (sideTable v)
def nearChange (s t u v : Trunk.Side) := edgePoly (innerTable s t)-edgePoly (innerTable u v)
def markChange (t v : Trunk.Side) :=
  typePower formalZ (centreType t)-typePower formalZ (centreType v)
def markedChange (s t u v : Trunk.Side) :=
  nearChange s t u v+markChange t v*neighbourPoly (band t)

lemma edge_add (A B : TypedTable) : edgePoly (A+B)=edgePoly A+edgePoly B := by
  simp [edgePoly,neighbourPoly]

lemma edge_form (T : TypedTable) :
    embedY LabelField (edgePoly T)=edgeSumAt formalY labelZ T := by
  simp [edgePoly,neighbourPoly,edgeSumAt,edgeIndex,formalY,varY,labelZ,constY,
    edgeWeight,map_multiset_sum,Function.comp_def,pow_add,mul_assoc]

lemma band_form (t : Trunk.Side) :
    embedY LabelField (neighbourPoly (band t))=bandSum formalY labelZ t := by
  simp [neighbourPoly,bandSum,formalY,varY,labelZ,constY,map_multiset_sum]
  rfl

variable {s t u v : Trunk.Side}

lemma Prepared.mark_form (p : Prepared s t u v) :
    embedY LabelField (markedChange s t u v)=markValue formalY labelZ s t-markValue formalY labelZ u v := by
  have r : bandSum formalY labelZ t=bandSum formalY labelZ v := by rw [bandSum,bandSum,p.band_eq]
  rw [markedChange,nearChange,markChange,map_add,map_sub,map_mul,map_sub,edge_form,edge_form,
    ←edge_weight_form,←edge_weight_form,band_form,markValue,markValue,r]
  unfold formalY labelZ
  ring

lemma split_limit {K : Type} [Field K] (x y a p c A B D E : K) (hy : y≠0)
    (h : y*p*((x-1)*(A/1+D)-(x-1)*(B/1+E))+0+
      a*c*y*((x-1)*(A/y+D)-(x-1)*(B/y+E))=0) (hx : x≠1) :
    y*(p+a*c)*(D-E)+(y*p+a*c)*(A-B)=0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
  rw [mul_zero]
  have h₁ : y*(A/y)=A := mul_div_cancel₀ _ hy
  have h₂ : y*(B/y)=B := mul_div_cancel₀ _ hy
  linear_combination h - a*c*(x-1)*h₁ + a*c*(x-1)*h₂

theorem Free.polynomial (e : Free s t u v) :
    weightsAt s (degree s)*farChange t v + weightsAt s (degree s-1)*markedChange s t u v=0 := by
  have h := e.first_mark
  simp only [Fin.sum_univ_three,baseLimit,markLimit,show parentBase formalY 0=1 from rfl,
    show parentBase formalY 2=formalY from rfl,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,zero_mul] at h
  have q := split_limit _ _ _ _ _ _ _ _ _ (varY_ne _) h labelZ_ne
  apply embedY_inj LabelField
  apply mul_left_cancel₀ (show formalY≠0 from varY_ne _)
  rw [map_zero,mul_zero,map_add,map_mul,map_mul,mul_add,←mul_assoc formalY (embedY LabelField
    (weightsAt s (degree s-1))),lower_form e.trees.left,e.mark_form,farChange,map_sub,
    edge_form,edge_form,weightsAt,map_add,off_form,third_form,←mul_assoc]
  exact q

end D7.Single
