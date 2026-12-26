import D7.RowRecStarUpper

/-! # Recovering the two lists of child types -/

noncomputable section
namespace D7.RowRec
open Trunk (degree leaves widths zeroRows childType centreType tipType positive direct)
open D7.Zero (childKinds)

variable {s t u v : Trunk.Side}

def bareLabels (s : Trunk.Side) := direct s+(zeroRows s).sum

def starInner (s t : Trunk.Side) := centreType t ::ₘ (positive s).map childType

lemma star_layout (s t : Trunk.Side) :
    starInner s t + (bareLabels s).map tipType =
      if zeroRows t=0 then upperHeads s t else centreType t ::ₘ upperHeads s t := by
  unfold starInner bareLabels upperHeads markedHeads
  rw [D7.Zero.neighbours_parts,Multiset.map_add,Multiset.cons_add,add_left_comm]
  split <;> simp only [Multiset.cons_add,add_assoc]

lemma StarData.layout (e : StarData s t u v) :
    starInner s t + (bareLabels s).map tipType =
      starInner u v + (bareLabels u).map tipType := by
  rw [star_layout,star_layout,e.upper_heads]
  by_cases ht : zeroRows t=0
  · rw [ite_eq_left ht,ite_eq_left (e.no_other ht)]
  rw [ite_eq_right ht,ite_eq_right (show zeroRows v≠0 from fun h => ht (e.reversed.no_other h)),
    e.mark ht]

lemma star_layout_filter (s : Trunk.Side) (ht : Trunk.children t≠0) :
    ((starInner s t + (bareLabels s).map tipType).filter fun p => p.1≠0)=starInner s t := by
  rw [Multiset.filter_add]
  have h : (((bareLabels s).map tipType).filter fun p => p.1≠0) = 0 := by
    simp [Multiset.filter_map,tipType]
  rw [h,add_zero]
  apply Multiset.filter_eq_self.mpr
  intro p hp
  rcases Multiset.mem_cons.mp hp with rfl|hp
  · exact (Trunk.centre_positive ht).ne'
  obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hp
  exact (State.positive_size hj).ne'

lemma StarData.inner_first (e : StarData s t u v) : starInner s t=starInner u v := by
  rw [←star_layout_filter s e.trees.right,e.layout,star_layout_filter u e.trees.symm.right]

lemma StarData.bare_labels (e : StarData s t u v) : bareLabels s=bareLabels u := by
  have h := e.layout
  rw [e.inner_first] at h
  have k := congrArg (Multiset.map Prod.snd) (add_left_cancel h)
  simpa only [Multiset.map_map,Function.comp_def,tipType,Multiset.map_id'] using k

lemma StarData.inner_last (e : StarData s t u v) : (positive t).map childType=(positive v).map childType := by
  have h := marked_inner e.toOne
  rw [Multiset.map_add,Multiset.map_add,←Multiset.cons_add,←Multiset.cons_add,←starInner,
    ←starInner,e.inner_first] at h
  exact add_left_cancel h

theorem StarData.near (e : StarData s t u v) :
    centreType t ::ₘ childKinds s=centreType v ::ₘ childKinds u := by
  rw [D7.Zero.child_kinds_split,D7.Zero.child_kinds_split,Multiset.add_comm,
    Multiset.add_comm _ ((positive u).map _),←Multiset.cons_add,←Multiset.cons_add,
    ←starInner,←starInner,e.inner_first,e.spokes]

theorem StarData.far (e : StarData s t u v) : childKinds t=childKinds v := by
  rw [D7.Zero.child_kinds_split,D7.Zero.child_kinds_split,e.inner_last,e.isolates]

end D7.RowRec
