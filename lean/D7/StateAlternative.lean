import D7.StateRival
import D7.PeelLink

/-!
# The only possible change of centre status

Count the nonsingleton components in the positive forest. A pair of
positive centres contributes exactly one such component. If one
centre becomes zero, its children give disjoint nontrivial stars.
The other centre is then isolated, and the first tree has no positive
children. No diameter calculation for a component is required.
-/

noncomputable section
namespace D7.State
open D7.Trunk

def large (n : ℕ) : ℕ := if 1 < n then 1 else 0
def nonsingletons (s : Multiset Zero.Component) := (s.map fun c => large c.order).sum

lemma nontrivial_add (s t : Multiset Zero.Component) :
    nonsingletons (s+t) = nonsingletons s + nonsingletons t := by simp [nonsingletons]

lemma nontrivial_singles (s : Side) : nonsingletons (Zero.singletonParts s) = 0 := by
  simp [nonsingletons,Zero.singletonParts,Zero.singletonPart,large]

lemma nontrivial_stars (s : Side) :
    nonsingletons ((Zero.posStars s).map Zero.starPart) = (positive s).card := by
  induction s using Multiset.induction_on with
  | empty => simp [nonsingletons,Zero.posStars,positive,children]
  | cons b s ih =>
    rw [Zero.posStars_cons]
    by_cases h : Trunk.label b=0
    · rw [ite_eq_left h,ih]
      by_cases hr : row b = 0 <;> simp [positive,children,h,hr]
    rw [ite_eq_right h,Multiset.map_cons,nonsingletons,Multiset.map_cons,Multiset.sum_cons,
      ←nonsingletons,ih]
    have e : (Zero.starPart (Trunk.star (row b).card)).order = 1+(row b).card := by
      simp [Zero.starPart,Zero.starOrder,Trunk.star]
    rw [e]
    by_cases hr : row b=0
    · simp [positive,children,hr,large]
    have hp := Multiset.card_pos.mpr hr
    simp [positive,children,hr,h,large,hp,add_comm]

lemma one_component {s t : Side} (hs : Trunk.leaves s ≠ 0) (ht : Trunk.leaves t ≠ 0) :
    nonsingletons (Zero.positiveParts s t) = 1 := by
  have h : 1 < Zero.rootOrder s + Zero.rootOrder t := by
    have := (Zero.tree_root s).pos
    have := (Zero.tree_root t).pos
    omega
  rw [Zero.positiveParts,ite_eq_right hs,ite_eq_right ht,nontrivial_add,nontrivial_add,
    nontrivial_singles,nontrivial_singles]
  simp [nonsingletons,Zero.pairPart,large,h]

lemma split_components {u : Side} (w : Side) (hu : Trunk.leaves u = 0) :
    nonsingletons (Zero.positiveParts u w) =
      (positive u).card + large (Zero.rootOrder w) := by
  rw [Zero.positiveParts,ite_eq_left hu,Zero.apart,nontrivial_add,nontrivial_stars]
  have h : nonsingletons (Zero.rootPart w ::ₘ Zero.singletonParts w) =
      large (Zero.rootOrder w) + nonsingletons (Zero.singletonParts w) := by
    simp [nonsingletons,Zero.rootPart]
  rw [h,nontrivial_singles,add_zero]

structure Alternative (s t u w : Side) (j : Tag) : Prop where
  compare : Match s t u w
  left : Trunk.leaves s ≠ 0
  right : Trunk.leaves t ≠ 0
  gone : Trunk.leaves u = 0
  free : widths u = 0
  kept : Trunk.leaves w ≠ 0
  first : positive s = 0
  second : positive t = 0
  single : positive u = {j}
  lone : effective w = 0

variable {s t u w : Side}

lemma alternative_of_match (m : Match s t u w)
    (hs : Trunk.leaves s ≠ 0) (ht : Trunk.leaves t ≠ 0)
    (hu : Trunk.leaves u = 0) (hd : widths u = 0) (hw : Trunk.leaves w ≠ 0) :
    ∃ j, Alternative s t u w j := by
  have h := Zero.recover_components m (.inl ⟨hs,ht⟩) (.inr (.inl ⟨hu,hd,hw⟩))
  have hc := congrArg (fun z => (z.map fun p => large p.1).sum) h
  simp only [Multiset.map_map] at hc
  change nonsingletons (Zero.positiveParts s t) = nonsingletons (Zero.positiveParts u w) at hc
  rw [one_component hs ht,split_components w hu] at hc
  have hp := Multiset.card_pos.mpr m.left'
  rw [zero_child_count,hd,Multiset.card_zero] at hp
  have hn : (positive u).card=1 := by omega
  have hr : ¬1 < Zero.rootOrder w := by
    intro hl
    rw [large,ite_eq_left hl] at hc
    omega
  rw [Zero.root_order] at hr
  obtain ⟨a,b⟩ := Zero.no_posStars (s:=w) (by omega)
  have cnt := m.count
  rw [allChildren,allChildren,Multiset.card_add,Multiset.card_add,child_profile,child_profile,
    child_profile,child_profile,a,hd,Multiset.card_zero,Multiset.card_zero] at cnt
  have widthsEq := congrArg Multiset.card (independent_weights m hs ht hu hd hw)
  rw [Multiset.card_add,Multiset.card_cons] at widthsEq
  obtain ⟨j,hj⟩ := Multiset.card_eq_one.mp hn
  refine ⟨j,m,hs,ht,hu,hd,hw,Multiset.card_eq_zero.mp (by omega),
    Multiset.card_eq_zero.mp (by omega),hj,?_⟩
  simp [effective,a,b]

end D7.State

