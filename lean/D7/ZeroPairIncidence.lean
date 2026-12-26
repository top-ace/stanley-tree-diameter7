import D7.ZeroPairBase

/-!
# The unequal-weight edge incidence

Orient the lower degree first. The incidence equation divided by its
lowest possible power determines the direct terminals of that side.
A possible discrepancy on the higher side must occur at a centre
with a unique positive child in both trees.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk

def centreChange (s u : Trunk.Side) :=
  neighbourPoly (neighbours s) - neighbourPoly (neighbours u)

def directChange (s u : Trunk.Side) := labelSum formalZ (direct s) - labelSum formalZ (direct u)

variable {s t u v : Trunk.Side}

lemma edge_weight (a y : JointField) (hs : widths s=0) (ht : widths t=0) :
    centreW y a s t = a*y^degree s*(1-y^degree t) := by
  simp [centreW,chosen,plain,onWeight,offWeight,hs,ht]

lemma EdgePair.polynomial (m : EdgePair s t u v) :
    X^degree s * (1-X^degree t) * centreChange s u +
      X^degree t * (1-X^degree s) * centreChange t v = 0 := by
  have h := observed_centres formalY labelZ formalA m.compare m.toAligned
    m.no_dark.1 m.no_dark.2 (varY_ne _) (varY_ne_one _) (tilt_condition formalZ_ne)
    (formal_shares formalZ)
  rw [edge_weight _ _ m.free m.other,edge_weight _ _ m.other m.free,
    neighbour_lift,neighbour_lift,neighbour_lift,neighbour_lift] at h
  apply embedY_inj LabelField
  apply mul_left_cancel₀ (show formalA ≠ 0 from embedY_ne (tilt_ne formalZ_ne))
  simp only [centreChange,map_add,map_mul,map_pow,map_sub,map_zero,map_one]
  unfold formalY varY at h
  linear_combination h

lemma EdgePair.divided (m : EdgePair s t u v) (d : degree s < degree t) :
    (1-X^degree t) * centreChange s u +
      X^(degree t-degree s) * (1-X^degree s) * centreChange t v = 0 := by
  have h := m.polynomial
  apply mul_left_cancel₀ (pow_ne_zero (degree s) X_ne_zero)
  rw [mul_zero,mul_add,←mul_assoc,←mul_assoc _ (_ * _),←mul_assoc,←pow_add,
    Nat.add_sub_of_le d.le]
  exact h

lemma neighbour_add (a b : Multiset Kind) :
    neighbourPoly (a+b) = neighbourPoly a + neighbourPoly b := by simp [neighbourPoly]

lemma direct_term (s : Trunk.Side) : neighbourPoly (neighbours s) =
    C (labelSum formalZ (direct s)) + neighbourPoly ((positive s).map childType) := by
  rw [neighbours_parts,neighbour_add]
  simp [neighbourPoly,labelSum,Multiset.map_map,Function.comp_def,tipType,map_multiset_sum]

lemma direct_at_zero (s : Trunk.Side) :
    eval 0 (neighbourPoly (neighbours s)) = labelSum formalZ (direct s) := by
  rw [direct_term,eval_add,eval_C]
  have h : (neighbourPoly ((positive s).map childType)).coeff 0 = 0 := by
    rw [coefficient_labels]
    have k : labelsAt ((positive s).map childType) 0 = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hi
      obtain ⟨hj,h⟩ := Multiset.mem_filter.mp hj
      obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hj
      exact (State.positive_size hp).ne h
    simp [k,labelSum]
  rw [←coeff_zero_eq_eval_zero,h,add_zero]

lemma EdgePair.direct_first (m : EdgePair s t u v) (d : degree s < degree t) :
    direct s=direct u := by
  have e := congrArg (eval 0) (m.divided d)
  have ht : 0 < degree t := centre_positive m.compare.right
  rw [eval_add,eval_mul,eval_sub,eval_one,eval_X_pow,zero_pow ht.ne',sub_zero,one_mul,
    eval_mul,eval_mul,eval_X_pow,zero_pow (Nat.sub_pos_of_lt d).ne',zero_mul,zero_mul,
    add_zero,eval_zero,centreChange,eval_sub,direct_at_zero,direct_at_zero] at e
  exact label_injective (sub_eq_zero.mp e)

lemma EdgePair.combined_change (m : EdgePair s t u v) (d : degree s < degree t) :
    centreChange s u + centreChange t v = C (directChange t v) := by
  have h := congrArg neighbourPoly (m.compare.positive_types (aligned_centres m.toAligned))
  rw [Multiset.map_add,Multiset.map_add,neighbour_add,neighbour_add] at h
  rw [centreChange,centreChange,direct_term,direct_term,direct_term,direct_term,
    m.direct_first d,directChange,map_sub]
  linear_combination h

lemma EdgePair.high_single (m : EdgePair s t u v) (d : degree s < degree t)
    (h : direct t ≠ direct v) : (positive t).card=1 := by
  have ht : 0 < (children t).card := Multiset.card_pos.mpr m.compare.right
  have hl : ¬ 2 ≤ (children t).card := by
    intro k
    rcases State.branching_centres m.compare with ⟨_,b⟩|⟨_,b⟩
    · exact h (b.2 k)
    have e : degree t=degree u := by rw [degree_eq,degree_eq,b.1,b.2 k]
    exact d.ne (m.headA.trans e.symm)
  rw [zero_child_count,m.other,Multiset.card_zero] at ht hl
  omega

end D7.Zero
