import D7.TypeFormula

/-!
# The unassigned list of child tags

Both layers discarded by pruning can be recovered from the vertex types
and this single list. The two centre labels need no prescribed order.
-/
noncomputable section
open scoped Classical
namespace D7.Trunk
open Geometry Edges Graph Cuts State

abbrev Alive (s : Side) := children s ≠ 0
abbrev TypesAgree (s t u v : Side) :=
  types (n:=2) s + types (n:=2) t = types (n:=2) u + types (n:=2) v

def centres (s t : Side) : Multiset Kind := {centreType s} + {centreType t}
def allChildren (s t : Side) := childData s + childData t

lemma all_eq (s t : Side) : allChildren s t = childData (s+t) := by
  simp [allChildren,childData,children]

lemma combined_types (s t : Side) : types (n:=2) s + types (n:=2) t =
    centres s t + (allChildren s t).map childType + (terminals s + terminals t).map tipType := by
  rw [type_formula,type_formula,centres,allChildren,Multiset.map_add,Multiset.map_add]
  ac_rfl

lemma keep_add (x y : Multiset Kind) : keepTips (x+y)=keepTips x + keepTips y :=
  Multiset.filter_add _ _ _

variable {s t u v : Side}

theorem terminals_eq (hs : Alive s) (ht : Alive t) (hu : Alive u) (hv : Alive v)
    (h : TypesAgree s t u v) : terminals s + terminals t = terminals u + terminals v := by
  have he := congrArg keepTips h
  rw [keep_add,keep_add,select_tips hs,select_tips ht,select_tips hu,select_tips hv,
      ←Multiset.map_add,←Multiset.map_add] at he
  exact Multiset.map_injective tipType_inj he

theorem residual_eq (hs : Alive s) (ht : Alive t) (hu : Alive u) (hv : Alive v)
    (h : TypesAgree s t u v) :
    centres s t + (allChildren s t).map childType =
    centres u v + (allChildren u v).map childType := by
  have he := terminals_eq hs ht hu hv h
  unfold TypesAgree at h
  rw [combined_types,combined_types,he] at h
  exact add_right_cancel h

lemma direct_add (s t : Side) : direct (s+t) = direct s + direct t := by
  simp [direct,active]

lemma terminals_add (s t : Side) : terminals (s+t) = terminals s + terminals t := by
  simp only [terminals,tips,direct_add,Multiset.map_add,Multiset.sum_add]
  ac_rfl

lemma centre_leaves (s t : Side) :
    ((centres s t).map Prod.snd).sum=Trunk.leaves (s+t) := by
  simp [centres,centreType,Trunk.leaves]

lemma rebuild (s : Side) : s=Multiset.replicate (Trunk.leaves s) 0 + active s :=
  (split_null s).symm

theorem pool_iff_children (hs : Alive s) (ht : Alive t) (hu : Alive u) (hv : Alive v)
    (h : TypesAgree s t u v) : s+t=u+v ↔ allChildren s t=allChildren u v := by
  constructor
  · intro e
    rw [all_eq,all_eq,e]
  intro e
  have r := residual_eq hs ht hu hv h
  rw [e] at r
  have c : centres s t=centres u v := add_right_cancel r
  have m : Trunk.leaves (s+t)=Trunk.leaves (u+v) := by
    rw [←centre_leaves,←centre_leaves,c]
  have a : active (s+t)=active (u+v) := by
    apply active_from
    · rwa [←all_eq,←all_eq]
    rw [terminals_add,terminals_add]
    exact terminals_eq hs ht hu hv h
  refine (rebuild (s+t)).trans (Eq.trans ?_ (rebuild (u+v)).symm)
  rw [m,a]

theorem combine (hz : zeroRows s + zeroRows t = zeroRows u + zeroRows v)
    (hp : positive s + positive t = positive u + positive v) :
    allChildren s t=allChildren u v := by
  have h (b c : Side) : allChildren b c =
      (zeroRows b + zeroRows c).map (Prod.mk 0) + (positive b + positive c) := by
    rw [allChildren,←split_children,←split_children,Multiset.map_add]
    ac_rfl
  rw [h,h,hz,hp]

theorem split_from_lists (hs : Alive s) (ht : Alive t) (hu : Alive u) (hv : Alive v)
    (h : TypesAgree s t u v) (hc : cutTable (n:=2) s t = cutTable (n:=2) u v)
    (hz : zeroRows s + zeroRows t = zeroRows u + zeroRows v)
    (hp : positive s + positive t = positive u + positive v) :
    s=u ∧ t=v ∨ s=v ∧ t=u :=
  diameter_seven_allocation s t u v ((pool_iff_children hs ht hu hv h).mpr (combine hz hp)) hc

end D7.Trunk
