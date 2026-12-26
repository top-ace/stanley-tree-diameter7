import D7.SingleIsolate

/-! # The two polynomial weights of the bare centre -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero RowRec

def offProduct (s : Trunk.Side) := ((widths s).map (offPoly formalZ)).prod
def onProduct (s : Trunk.Side) := ((widths s).map (onPoly LabelField)).prod
def thirdWeight (s : Trunk.Side) (d : ℕ) := tiltPoly formalZ * X^d * onProduct s
def weightsAt (s : Trunk.Side) (d : ℕ) := offProduct s + thirdWeight s d

lemma off_eval (s : Trunk.Side) : eval formalZ (offProduct s)=1 := by
  rw [offProduct,←coe_evalRingHom,map_multiset_prod,Multiset.map_map]
  simp [Function.comp_def,offPoly,tiltPoly]

lemma weights_eval (s : Trunk.Side) (d : ℕ) : eval formalZ (weightsAt s d)=1 := by
  simp [weightsAt,thirdWeight,off_eval,tiltPoly]

lemma weights_ne (s : Trunk.Side) (d : ℕ) : weightsAt s d≠0 := by
  intro h
  simpa [h] using weights_eval s d

lemma off_form (s : Trunk.Side) : embedY LabelField (offProduct s)=plain formalY formalA s := by
  rw [offProduct,map_multiset_prod,Multiset.map_map,plain,offWeight]
  exact congrArg Multiset.prod (Multiset.map_congr rfl (fun p _ => (off_embed formalZ p).symm))

lemma on_form (s : Trunk.Side) :
    embedY LabelField (onProduct s)=((widths s).map (onFactor formalY)).prod := by
  rw [onProduct,map_multiset_prod,Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl (fun p _ => (on_embed LabelField p).symm))

lemma third_form (s : Trunk.Side) :
    embedY LabelField (thirdWeight s (degree s))=formalA*chosen formalY s := by
  rw [thirdWeight,map_mul,map_mul,map_pow,on_form,mul_assoc]
  rfl

lemma lower_form {s : Trunk.Side} (h : Alive s) :
    formalY*embedY LabelField (weightsAt s (degree s-1)) =
      formalY*plain formalY formalA s + formalA*chosen formalY s := by
  have k : 1≤degree s := centre_positive h
  have r : X*thirdWeight s (degree s-1)=thirdWeight s (degree s) := by
    rw [thirdWeight,thirdWeight,←mul_assoc,mul_left_comm X,←pow_succ',Nat.sub_add_cancel k]
  rw [weightsAt,map_add,off_form,mul_add,←third_form,←r,map_mul]
  rfl

lemma lower_ne {s : Trunk.Side} (h : Alive s) :
    formalY*plain formalY formalA s + formalA*chosen formalY s≠0 := by
  rw [←lower_form h]
  exact mul_ne_zero (varY_ne _) (embedY_ne (weights_ne _ _))

end D7.Single
