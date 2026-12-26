import D7.RowRecStarCap

/-!
# The complete list seen at the zero centre

At the upper end in Y each terminal at a spoke receives weight one.
The marked centre neighbours, together with all these terminals,
are therefore determined as a multiset of types.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.RowRec
open Trunk (widths zeroRows degree tipType)
open D7.Zero (varY constY varY_ne typeValue labelSum formalZ LabelField neighbourPoly)

variable {K : Type} [Field K] {z : K} {s t u v : Trunk.Side}

lemma cap_value (hz : z≠1) (s t : Trunk.Side) :
    rawStar (varY K)⁻¹ (constY z) (capTilt z) s t /
      (capTilt z*D7.Zero.chosen (varY K)⁻¹ s) =
    typeValue (varY K)⁻¹ (constY z) (markedHeads s t) + starRegular z s := by
  rw [rawStar,starLoad,add_div,mul_div_cancel_left₀ _ (cap_den_ne hz s),
    starRegular,starRatio,div_mul_eq_mul_div]
  ring

lemma StarData.upper_eq (e : StarData s t u v) (hz : z≠1) :
    typeValue (varY K)⁻¹ (constY z) (markedHeads s t) -
      typeValue (varY K)⁻¹ (constY z) (markedHeads u v) =
    starRegular z u-starRegular z s := by
  have m := e.raw_star (varY K)⁻¹ (constY z) (capTilt z) (inv_ne_zero (varY_ne _))
    (inv_ne_one.mpr (D7.Zero.varY_ne_one _)) (cap_rule hz) (cap_regular hz)
  have cs : D7.Zero.chosen (varY K)⁻¹ s=D7.Zero.chosen (varY K)⁻¹ u := by
    rw [D7.Zero.chosen,D7.Zero.chosen,e.radius,e.spokes]
  have r := cap_value hz s t
  rw [m,cs,cap_value hz] at r
  linear_combination -r

lemma StarData.upper_polynomial (e : StarData s t u v) :
    neighbourPoly (markedHeads s t)-neighbourPoly (markedHeads u v)=
    C (labelSum formalZ (zeroRows u).sum-labelSum formalZ (zeroRows s).sum) := by
  apply bounded_reflection
  rw [map_sub,reflected_types,reflected_types,e.upper_eq D7.Zero.formalZ_ne]
  exact (cap_regular_at D7.Zero.formalZ_ne u).sub (cap_regular_at D7.Zero.formalZ_ne s)

def upperHeads (s t : Trunk.Side) := markedHeads s t + (zeroRows s).sum.map tipType

lemma upper_image (s t : Trunk.Side) :
    neighbourPoly (upperHeads s t) =
      neighbourPoly (markedHeads s t) + C (labelSum formalZ (zeroRows s).sum) := by
  simp [upperHeads,neighbourPoly,labelSum,Multiset.map_map,Function.comp_def,tipType,map_multiset_sum]

theorem StarData.upper_heads (e : StarData s t u v) : upperHeads s t=upperHeads u v := by
  apply D7.Zero.neighbour_injective
  rw [upper_image,upper_image]
  have h := e.upper_polynomial
  rw [map_sub] at h
  linear_combination h

end D7.RowRec
