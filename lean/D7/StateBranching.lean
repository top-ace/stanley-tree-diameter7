import D7.StateBranch

/-!
# Number of branches on each side and the known centre rows

Orient both trees simultaneously. Paired sides have the same number
of children. Whenever that number is at least two, their direct
terminal lists are identical. These conclusions do not assume the
centre labels or identify a centre by its degree.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable {s t u w : Side}

theorem hints_eq (m : Match s t u w) :
    ({hint s,hint t} : Multiset Row) = {hint u,hint w} := by
  have h := congrArg (Multiset.map recoverCentre) (monic_rows m)
  simp only [Multiset.map_add,hint_map m.left,hint_map m.right,hint_map m.left',
    hint_map m.right'] at h
  have e (a b : Side) :
      ({hint a} + Multiset.replicate (children a).card 0) +
        ({hint b} + Multiset.replicate (children b).card 0) =
      ({hint a,hint b} : Multiset Row) + Multiset.replicate (allChildren a b).card 0 := by
    rw [allChildren,childData,childData,Multiset.card_add,Multiset.card_map,
      Multiset.card_map,Multiset.replicate_add,
      show ({hint a,hint b} : Multiset Row) = {hint a}+{hint b} from
        (Multiset.singleton_add _ _).symm]
    ac_rfl
  rw [e,e,m.count] at h
  exact add_right_cancel h

def matchedSide (s u : Side) : Prop :=
  (children s).card = (children u).card ∧
    (2 ≤ (children s).card → direct s = direct u)

lemma match_hint (hs : Alive s) (hu : Alive u) (he : hint s = hint u) : matchedSide s u := by
  have e : (children s).card = (children u).card := by
    rw [←hint_count hs,←hint_count hu,he]
  refine ⟨e,fun h => ?_⟩
  rw [hint,ite_eq_left h,hint,ite_eq_left (h.trans_eq e),centralRow,centralRow,e] at he
  exact add_left_cancel he

theorem branching_centres (m : Match s t u w) :
    matchedSide s u ∧ matchedSide t w ∨ matchedSide s w ∧ matchedSide t u := by
  have h := hints_eq m
  have hm : hint s ∈ ({hint u,hint w} : Multiset Row) := by rw [←h]; simp
  rcases (show hint s=hint u ∨ hint s=hint w by simpa using hm) with e|e
  · rw [e] at h
    have he := Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp h)
    exact .inl ⟨match_hint m.left m.left' e,match_hint m.right m.right' he⟩
  rw [e,show ({hint u,hint w} : Multiset Row) = {hint w,hint u} from
    Multiset.cons_swap _ _ 0] at h
  have he := Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp h)
  exact .inr ⟨match_hint m.left m.right' e,match_hint m.right m.left' he⟩

theorem branch_counts (m : Match s t u w) :
    ({(children s).card,(children t).card} : Multiset ℕ) =
      {(children u).card,(children w).card} := by
  rcases branching_centres m with ⟨a,b⟩|⟨a,b⟩
  · rw [a.1,b.1]
  rw [a.1,b.1]
  exact Multiset.cons_swap _ _ 0

end D7.State

