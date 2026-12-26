import D7.ForestMatch

/-!
# Reading the case number and the induced forest from unmarked cuts
-/
noncomputable section
namespace D7.Trunk
open D7.Zero (Weights)

def zeros (k : Multiset Kind) := (k.filter fun p => p.2=0).map Prod.fst

lemma zero_additive (x y : Multiset Kind) : zeros (x+y)=zeros x + zeros y := by
  simp [zeros]

lemma zeros_centre (s : Side) : zeros {centreType s}=zhead s := by
  by_cases h : leaves s=0
  · have a : (({centreType s} : Multiset Kind).filter fun p => p.2=0) = {centreType s} :=
      Multiset.filter_eq_self.mpr (by simp [centreType,h])
    rw [zeros,a,Multiset.map_singleton,zhead,ite_eq_left h]
    rfl
  simp [zeros,centreType,zhead,h]

lemma zeros_child (s : Side) : zeros ((childData s).map childType)=widths s := by
  simp only [zeros,childData,widths,zeroRows,Multiset.filter_map,Multiset.map_map]
  rfl

theorem zero_labels (s t : Side) : zeros (inner s t) = Zero.weights (configuration s t) := by
  rw [config_pool,inner,centres,allChildren,Multiset.map_add]
  simp only [zero_additive,zeros_centre,zeros_child,zside]
  ac_rfl

variable {s t u w : Side}

theorem Match.weights (m : Match s t u w) :
    Zero.weights (configuration s t) = Zero.weights (configuration u w) := by
  rw [←zero_labels,←zero_labels,m.interior]

theorem Match.encoding (m : Match s t u w) :
    Zero.code (configuration s t)=Zero.code (configuration u w) := by
  rw [config_code,config_code,m.zeroInvariant]

theorem Match.nu_eq (m : Match s t u w) : nu s t=nu u w :=
  Zero.matching_eq (configuration_regular m.left m.right)
    (configuration_regular m.left' m.right') m.weights m.encoding

theorem Match.forest (m : Match s t u w) (h : visible s t=visible u w) :
    Zero.same (configuration s t) (configuration u w) := by
  have a := configuration_regular m.left m.right
  rw [h] at a
  exact Zero.forest_recover a (configuration_regular m.left' m.right') m.weights m.encoding

lemma nu_cases (s t : Side) : nu s t=0 ∨ nu s t=1 ∨ nu s t=2 := by
  unfold nu
  cases configuration s t <;> simp [Zero.matching]

theorem nu_two (s t : Side) :
    nu s t=2 ↔ leaves s=0 ∧ leaves t=0 ∧ widths s≠0 ∧ widths t≠0 := by
  unfold nu configuration twoHeads onlyStar
  split_ifs <;> simp_all [Zero.matching]

theorem nu_zero (s t : Side) :
    nu s t=0 ↔ (leaves s≠0 ∨ leaves t≠0) ∧ (leaves s=0 → widths s=0) ∧
      (leaves t=0 → widths t=0) := by
  unfold nu configuration twoHeads onlyStar
  split_ifs <;> simp_all [Zero.matching]

theorem Match.both_bare (m : Match s t u w) (h : nu s t=2) :
    leaves s=0 ∧ leaves t=0 ∧ leaves u=0 ∧ leaves w=0 := by
  obtain ⟨a,b,_⟩ := (nu_two s t).mp h
  obtain ⟨c,d,_⟩ := (nu_two u w).mp (m.nu_eq.symm.trans h)
  exact ⟨a,b,c,d⟩

theorem Match.nonpaired (m : Match s t u w) (h : nu s t ≠ 2) :
    Zero.same (configuration s t) (configuration u w) := by
  have reg : Zero.regular (visible u w) (configuration s t) := by
    have g := configuration_regular m.left m.right
    unfold nu at h
    generalize configuration s t = F at g h ⊢
    cases F with
    | independent => exact g
    | single => exact g
    | paired => exact (h rfl).elim
  exact Zero.forest_recover reg (configuration_regular m.left' m.right') m.weights m.encoding

end D7.Trunk
