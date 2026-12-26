import D7.SingleUnmarked

/-! # Removing the common variable X from the marked equation -/
noncomputable section
namespace D7.Single
open Trunk D7.Zero RowRec

variable {K : Type} [Field K] (x y z a : K)

def reducedRoot (i : Fin 3) (k : Kind) :=
  edgeWeight y z k/(parentBase y i+x*edgeWeight y z k)

def reducedEdges (i : Fin 3) (T : TypedTable) :=
  (T.map fun r => reducedRoot x y z i r.1*tipSlope x z r.2).sum

def reducedSlope (s t : Trunk.Side) (i : Fin 3) :=
  reducedEdges x y z i (innerTable s t) + reducedEdges x y z 0 (sideTable t) +
    reducedRoot x y z i (centreType t)*changeAt x y z (band t)

def edgeSumAt (T : TypedTable) := (T.map fun r => edgeWeight y z r.1*z^r.2).sum

def bandSum (t : Trunk.Side) := ((band t).map (edgeWeight y z)).sum

def markValue (s t : Trunk.Side) :=
  edgeSumAt y z (innerTable s t) + edgeWeight y z (centreType t)*bandSum y z t

def markLimit (s t : Trunk.Side) (i : Fin 3) :=
  (z-1)*(markValue y z s t/parentBase y i + edgeSumAt y z (sideTable t))

lemma reduce_root (i : Fin 3) (k : Kind) :
    rootSlope x y z i k=x*reducedRoot x y z i k := by
  rw [rootSlope,reducedRoot,mul_div_assoc]

lemma reduce_edges (i : Fin 3) (T : TypedTable) :
    edgeSlope x y z i T=x*reducedEdges x y z i T := by
  rw [edgeSlope,reducedEdges,←Multiset.sum_map_mul_left]
  simp only [reduce_root,mul_assoc]

lemma reduce_mark (s t : Trunk.Side) (i : Fin 3) :
    markedSlope x y z s t i=x*reducedSlope x y z s t i := by
  rw [markedSlope,slant,reduce_edges,reduce_edges,reduce_root,reducedSlope,sideTable]
  ring

variable {s t u v : Trunk.Side}

lemma Free.reduce_marked (reg : TransRegular x y z) (r : y+a=z*(1+a)) (hx : x≠0)
    (e : Free s t u v) :
    ∑ i, markedBase x y z a s t i*(reducedSlope x y z s t i-reducedSlope x y z u v i)=0 := by
  have h := e.marked_identity x y z a reg r
  simp only [reduce_mark,←mul_sub] at h
  apply mul_left_cancel₀ hx
  rw [mul_zero,Finset.mul_sum]
  exact (Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)).trans h

lemma start_root {y : K} (hy : y≠0) (i : Fin 3) (k : Kind) :
    AtValue 0 (reducedRoot (varY K) (constY y) (constY z) i k)
      (edgeWeight y z k / parentBase y i) := by
  have e := kind_start y z k
  have b : AtValue 0 (parentBase (constY y) i) (parentBase y i) := by
    unfold parentBase
    split
    · exact at_literal _ _
    exact RowRec.at_one _
  have h : parentBase y i≠0 := by unfold parentBase;split <;> simp [hy]
  unfold reducedRoot
  simpa only [zero_mul,add_zero] using e.div (b.add ((at_var 0).mul e)) (by simp [h])

lemma start_edges {y : K} (hy : y≠0) (i : Fin 3) (T : TypedTable) :
    AtValue 0 (reducedEdges (varY K) (constY y) (constY z) i T)
      ((z-1)*edgeSumAt y z T/parentBase y i) := by
  rw [reducedEdges,edgeSumAt,div_eq_mul_inv,←Multiset.sum_map_mul_left,←Multiset.sum_map_mul_right]
  apply at_sum
  intro k _
  convert (start_root z hy i k.1).mul (tip_start z k.2) using 1
  ring

end D7.Single
