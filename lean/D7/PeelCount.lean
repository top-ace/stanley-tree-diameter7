import D7.PeelJoin

/-!
# The grading index is an observable of the original tree

The forced powers below a centre count its positive children and all
terminals below them. Adding the centre itself when positive gives
exactly the number of types with a positive second coordinate.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

def positiveTypes (m : Multiset Kind) := (m.filter fun p => p.2 ≠ 0).card

def sideCost (s : Trunk.Side) := belowCost s + if leaves s = 0 then 0 else 1

def positiveCount (s t : Trunk.Side) := sideCost s + sideCost t

lemma positiveTypes_add (m n : Multiset Kind) :
    positiveTypes (m+n) = positiveTypes m + positiveTypes n := by
  simp [positiveTypes]

lemma singleton_cost (p : Kind) :
    positiveTypes {p} = if p.2 = 0 then 0 else 1 := by
  change ((p ::ₘ (0 : Multiset Kind)).filter fun q => q.2 ≠ 0).card = _
  rw [Multiset.filter_cons]
  by_cases h : p.2 = 0 <;> simp [h]

lemma below_positive (b : Limb) : positiveTypes (State.below 2 b) = childCost b := by
  have e : positiveTypes ((row b).map tipType) = (row b).card := by
    have h : ((row b).map tipType).filter (fun p => p.2 ≠ 0) = (row b).map tipType := by
      apply Multiset.filter_eq_self.mpr
      intro x hx
      obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hx
      exact (row_pos b p hp).ne'
    rw [positiveTypes,h,Multiset.card_map]
  rw [branch_level, positiveTypes_add,e,childCost]
  by_cases hb : b = 0
  · subst b
    simp [label,positiveTypes]
  rw [ite_eq_right hb, singleton_cost, add_comm]
  rfl

lemma below_cost (s : Trunk.Side) :
    positiveTypes ((s.map fun b : Limb => State.below 2 b).sum) = belowCost s := by
  induction s using Multiset.induction_on with
  | empty => simp [positiveTypes,belowCost]
  | cons b s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,positiveTypes_add,below_positive,ih]
    simp [belowCost]

lemma side_cost (s : Trunk.Side) : positiveTypes (State.types (n:=2) s) = sideCost s := by
  change positiveTypes (State.label (n:=2) s ::ₘ
    (s.map fun b : Limb => State.below 2 b).sum) = _
  rw [side_level s,← Multiset.singleton_add,positiveTypes_add,below_cost,sideCost]
  rw [singleton_cost, add_comm]
  rfl

theorem positive_count_eq {s t u v : Trunk.Side} (m : Trunk.Match s t u v) :
    positiveCount s t = positiveCount u v := by
  have e := congrArg positiveTypes m.types
  rw [positiveTypes_add,positiveTypes_add,side_cost s,side_cost t,side_cost u,side_cost v] at e
  exact e

lemma positive_count_swap (s t : Trunk.Side) : positiveCount s t = positiveCount t s :=
  add_comm _ _

end D7.Zero
