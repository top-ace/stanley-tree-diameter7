import D7.SingleIdentify

/-! # Marked and unmarked incidences separate once the mark is fixed -/
noncomputable section
namespace D7.Single
open Trunk D7.Zero RowRec

variable {s t u v : Trunk.Side}

lemma Free.marked_zero (e : Free s t u v) (i : Fin 3) (h : i≠2) :
    markedSlope fx fy fz s t i=markedSlope fx fy fz u v i := by
  have a := e.placed.slope_eq fx fy fz 0
  have b : edgeSlope fx fy fz i=edgeSlope fx fy fz 0 := by
    funext T
    simp [edgeSlope,rootSlope,parentBase,h]
  rw [markedSlope,markedSlope,b,innerTable,innerTable,edgeSlope_add,edgeSlope_add,
    attached_slope,attached_slope,e.identify,e.band_eq]
  rw [e.identify] at a
  unfold slant at a ⊢
  unfold sideTable
  linear_combination a

lemma Free.marked_third (e : Free s t u v) :
    markedSlope fx fy fz s t 2=markedSlope fx fy fz u v 2 := by
  have h := e.marked_identity fx fy fz fa regular formal_condition
  rw [Fin.sum_univ_three,e.marked_zero 0 (by decide),e.marked_zero 1 (by decide),
    sub_self,sub_self,mul_zero,mul_zero,add_zero,zero_add] at h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp h).resolve_left
  have d := start_base labelZ (y:=formalY) (a:=formalA) (varY_ne _)
    (formal_shares formalZ) e.bare t 2
  exact d.nonzero (mul_ne_zero (mul_ne_zero formalA_ne (chosen_ne s)) (varY_ne _))

def shiftValue (T : TypedTable) := edgeSlope fx fy fz 2 T-edgeSlope fx fy fz 0 T

lemma Free.shift (e : Free s t u v) :
    shiftValue (innerTable s t)=shiftValue (innerTable u v) := by
  have a := e.marked_zero 0 (by decide)
  have b := e.marked_third
  simp only [markedSlope,e.identify,e.band_eq] at a b
  unfold shiftValue
  linear_combination b-a

lemma inner_pos (m : Alive t) (l : leaves t≠0) (r : Kind × ℕ) (h : r∈innerTable s t) :
    0<r.1.1 ∧ 0<r.1.2 ∧ 0<r.2 := by
  rcases Multiset.mem_add.mp h with h|h
  · exact side_valid s _ h
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp h
  exact ⟨centre_positive m,Nat.pos_of_ne_zero l,State.direct_pos _ hi⟩

lemma inner_at (s : Trunk.Side) (m : Alive t) (l : leaves t≠0) :
    AtValue (-1:JointField) (shiftValue (innerTable s t)) ((1-labelZ)*shiftedCost (innerTable s t)) := by
  unfold shiftValue edgeSlope shiftedCost tableCost lowerTable
  rw [Multiset.map_map,←Multiset.sum_map_sub,←Multiset.sum_map_sub,←Multiset.sum_map_mul_left]
  apply at_sum
  intro e he
  obtain ⟨hp,hr,ht⟩ := inner_pos m l e he
  have h := ((shifted_end formal_regular (varY_ne _) e.1 hp hr).mul
    (tip_end formal_regular ht)).sub ((root_end formal_regular e.1 hp).mul (tip_end formal_regular ht))
  simp only [Function.comp_apply,RowRec.lowerEdge]
  unfold fx fy fz
  convert h using 1
  ring

theorem Free.aggregates (e : Free s t u v) :
    innerTable s t=innerTable u v ∧ sideTable t=sideTable v := by
  have h := inner_at s e.trees.right e.lit
  rw [e.shift] at h
  have k := mul_left_cancel₀ (sub_ne_zero.mpr labelZ_ne.symm)
    (h.unique (inner_at u e.trees.right' e.lit'))
  have j := shifted_injective (inner_valid e.trees.right) (inner_valid e.trees.right') k
  have a := e.placed.table
  rw [←add_assoc,←add_assoc,←innerTable,←innerTable,j] at a
  exact ⟨j,add_left_cancel a⟩

end D7.Single
