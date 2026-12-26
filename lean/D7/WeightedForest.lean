import D7.Matching
import D7.StateBranching

/-!
# Weighted zero-forest recovery without a supplied centre weight

The cut table gives the two branching hints.  They provide exactly
the visible pair needed for the short side and four-vertex path cases.
-/
noncomputable section
namespace D7.Trunk

def branchHint (s : Side) : Multiset ℕ :=
  if 2 ≤ (children s).card then {degree s} else 0

lemma degree_eq (s : Side) : degree s=(children s).card+(direct s).card := by
  rw [degree,←State.centre_card,State.centralRow,Multiset.card_add,Multiset.card_replicate]

lemma hint_eq {s u : Side} (h : State.matchedSide s u) : branchHint s=branchHint u := by
  rw [branchHint,branchHint,degree_eq,degree_eq,←h.1]
  by_cases k : 2 ≤ (children s).card
  · rw [h.2 k]
  rw [ite_eq_right k,ite_eq_right k]

variable {s t u w : Side}

theorem Match.visible_eq (m : Match s t u w) : visible s t=visible u w := by
  change branchHint s + branchHint t = branchHint u + branchHint w
  rcases State.branching_centres m with ⟨a,b⟩|⟨a,b⟩
  · rw [hint_eq a,hint_eq b]
  rw [hint_eq a,hint_eq b,add_comm]

theorem Match.weighted (m : Match s t u w) :
    Zero.same (configuration s t) (configuration u w) :=
  m.forest m.visible_eq

lemma paired_config (h : nu s t=2) :
    configuration s t = .paired (degree s) (degree t) (widths s) (widths t) := by
  obtain ⟨a,b,c,d⟩ := (nu_two s t).mp h
  simp [configuration,a,b,twoHeads,c,d]

theorem Match.double (m : Match s t u w) (h : nu s t=2) :
    Zero.SameDouble (degree s) (degree t) (widths s) (widths t)
      (degree u) (degree w) (widths u) (widths w) := by
  have e := m.weighted
  rw [paired_config h,paired_config (m.nu_eq.symm.trans h)] at e
  exact e

theorem Match.heads (m : Match s t u w) (h : nu s t=2) :
    centres s t=centres u w := by
  obtain ⟨hs,ht,hu,hw⟩ := m.both_bare h
  simp only [centres,centreType,hs,ht,hu,hw]
  rcases m.double h with ⟨a,b,_⟩|⟨a,b,_⟩ <;> unfold degree at a b
  · rw [a,b]
  rw [a,b,add_comm]

theorem Match.child_types (m : Match s t u w) (hc : centres s t=centres u w) :
    (allChildren s t).map childType = (allChildren u w).map childType := by
  have e := m.interior
  rw [inner,inner,hc] at e
  exact add_left_cancel e

lemma positive_types (s : Side) :
    ((childData s).map childType).filter (fun a => a.2≠0)=(positive s).map childType := by
  simp only [positive,childData,Multiset.filter_map,Multiset.map_map]
  rfl

lemma zero_widths (s : Side) : (widths s).card=(zeroRows s).card := Multiset.card_map _ _

theorem Match.positive_types (m : Match s t u w) (hc : centres s t=centres u w) :
    (positive s + positive t).map childType = (positive u + positive w).map childType := by
  have e := congrArg (Multiset.filter fun a : Kind => a.2≠0) (m.child_types hc)
  simp only [allChildren,Multiset.map_add,Multiset.filter_add,Trunk.positive_types] at e
  simpa only [Multiset.map_add] using e

theorem Match.double_types (m : Match s t u w) (h : nu s t=2) :
    (positive s + positive t).map childType = (positive u + positive w).map childType :=
  m.positive_types (m.heads h)

theorem Match.no_positive (m : Match s t u w) (h : nu s t=2)
    (e : positive s + positive t=0) : positive u + positive w=0 := by
  have a := m.double_types h
  rw [e,Multiset.map_zero] at a
  exact Multiset.map_eq_zero.mp a.symm

lemma child_profile (s : Side) :
    (childData s).card=(widths s).card+(positive s).card := by
  rw [←split_children,Multiset.card_add,Multiset.card_map,zero_widths]

lemma zero_child_count (s : Side) :
    (children s).card=(widths s).card+(positive s).card := by
  simpa only [childData,Multiset.card_map] using child_profile s

lemma direct_total (s : Side) :
    degree s=(widths s).card+(positive s).card+(direct s).card := by
  rw [degree_eq,zero_child_count]

theorem weighted_from_graph {A B : Type} [Fintype A] [Fintype B]
    {G : SimpleGraph A} {H : SimpleGraph B}
    (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam=7) (e : OrdinaryCSFEq G H)
    (p : Geometry.Presentation G 2) (q : Geometry.Presentation H 2) :
    nu p.s p.t=nu q.s q.t ∧
      Zero.same (configuration p.s p.t) (configuration q.s q.t) := by
  have m := observations hg hh hd e p q
  exact ⟨m.nu_eq,m.weighted⟩

end D7.Trunk
