import D7.RowRecWhole

/-! # Specializing the cleared correction -/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

def Frame.changeRing (F : Frame R) : Frame S where
  d := φ F.d
  u := φ F.u
  x := φ ∘ F.x
  y := φ ∘ F.y
  b := φ ∘ F.b
  w := φ ∘ F.w

lemma specialize_pick (q : ℕ → R) (c : Row) :
    φ (twoPick q c)=twoPick (φ ∘ q) c := by
  induction c using Multiset.induction_on with
  | empty => simp [pick_empty]
  | cons i c ih =>
    rw [pick_cons,map_add,map_mul,ih,specialize_form,pick_cons,Function.comp_apply]

lemma specialize_replace (f g : Row → R) (W : Side) :
    φ (replaceOne f g W)=replaceOne (φ ∘ f) (φ ∘ g) W := by
  induction W using Multiset.induction_on with
  | empty => simp [replace_empty]
  | cons c W ih =>
    rw [replace_cons,map_add,map_mul,map_mul,ih,replace_cons,_root_.map_multiset_prod,
      Multiset.map_map,Function.comp_apply,Function.comp_apply]

lemma specialize_psi (y : ℕ → R) (P : R[X]) :
    φ (Hub.psi y P)=Hub.psi (φ ∘ y) (P.map φ) := by
  rw [Hub.psi,Hub.natural_phi,map_zero]
  rfl

variable (F : Frame R)

lemma term_cast : mapRingHom φ ∘ term F=term (F.changeRing φ) := by
  funext i
  simp only [Function.comp_apply,term,Hub.edgeVar,coe_mapRingHom,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_sub,map_C,map_X,Frame.changeRing]

lemma head_cast : mapRingHom φ ∘ headFactor F.x=headFactor (F.changeRing φ).x := by
  funext c
  rw [Function.comp_apply,coe_mapRingHom,headFactor,Polynomial.map_add,map_X,map_C,
    specialize_form]
  rfl

lemma revised_cast : mapRingHom φ ∘ revised F=revised (F.changeRing φ) := by
  funext c
  rw [Function.comp_apply,coe_mapRingHom,revised,Polynomial.map_add,map_C,
    pairWeight,specialize_psi,←coe_mapRingHom,specialize_pick,term_cast,
    map_mul (mapRingHom φ),specialize_form,term_cast,coe_mapRingHom,Hub.edgeVar,
    Polynomial.map_sub,map_X,map_C]
  rfl

lemma open_cast (W : Side) (D : Row) :
    (firstOpen F W D).map φ=firstOpen (F.changeRing φ) W D := by
  rw [firstOpen,Polynomial.map_add,Polynomial.map_mul,specialize_full,←coe_mapRingHom,
    specialize_form,term_cast,specialize_replace,head_cast,revised_cast]
  rfl

lemma closed_cast (W : Side) (D : Row) :
    φ (firstClosed F W D)=firstClosed (F.changeRing φ) W D := by
  rw [firstClosed,map_add φ,specialize_psi,open_cast,map_mul φ,map_mul φ,
    constantCoeff_apply,←coeff_map,specialize_full]
  rfl

theorem whole_cast (A B : Side) (D E : Row) :
    φ (whole F A B D E)=whole (F.changeRing φ) A B D E := by
  rw [whole,map_add φ,map_add φ,map_mul φ,map_mul φ,map_mul φ,closed_cast,closed_cast,
    specialize_psi,specialize_psi,specialize_psi,Polynomial.map_mul,Polynomial.map_mul,
    Hub.edgeVar,Polynomial.map_sub,map_X,map_C]
  simp only [specialize_full]
  rfl

end D7.RowRec
