import D7.RowRecPairKernel

/-!
# The preferred first row is independent of the second row

At the smaller of two different roots the exponent is already
different. The joint numerator is supported strictly above that
index. At a common root the joint numerator cancels in the comparison.
-/

noncomputable section
namespace D7.RowRec
open Trunk (Tag)
open Deck (Bag)
open Pole (basis Layer)

def ranking (a : Tag) := rootFront a.1 a.2
def jointRank (a b : Tag) := jointFront a.1 b.1 a.2 b.2

variable {j : ℕ} {a b : Tag}

lemma root_fewer (ha : Pole.Regular j a) (hb : Pole.Regular j b) (lt : a.1<b.1) :
    ranking a a.1<ranking b a.1 := by
  have k := Pole.other_root b.2 b.2 lt.ne
  unfold ranking rootFront
  simp only [Pi.add_apply,Pi.neg_apply,basis,ite_true,ite_eq_right lt.ne,
    Pole.top_root _ _ ha.2.1]
  rw [ha.2.2]
  have m := Multiset.count_le_card a.1 b.2
  rw [hb.2.2] at m
  omega

lemma ranking_inj (ha : Pole.Regular j a) (hb : Pole.Regular j b) (e : ranking a=ranking b) :
    a=b := by
  rcases lt_trichotomy a.1 b.1 with h|h|h
  · exact ((root_fewer ha hb h).ne (congrFun e _)).elim
  · unfold ranking rootFront at e
    rw [←h] at e
    exact Prod.ext h (Pole.inject ha.1 (ha.2.2.trans hb.2.2.symm) (add_left_cancel e))
  exact ((root_fewer hb ha h).ne (congrFun e.symm _)).elim

lemma jointRank_swap (a b : Tag) : jointRank a b=jointRank b a := by
  rw [jointRank,jointRank,jointFront,jointFront,firstShift,firstShift,add_comm a.1 b.1]
  abel

lemma ranking_lift (ha : Pole.Regular j a) (hb : Pole.Regular j b) (x : Tag)
    (hx : 0<x.1) (e : toLex (ranking a)<toLex (ranking b)) :
    toLex (jointRank a x)<toLex (jointRank b x) := by
  have eq (c : Tag) : jointRank c x=ranking c+basis (c.1+x.1)+ranking x := rfl
  rw [eq,eq,toLex_add (ranking a + _),toLex_add (ranking b + _),add_lt_add_iff_right]
  by_cases same : a.1=b.1
  · rw [same,toLex_add,toLex_add,add_lt_add_iff_right]
    exact e
  obtain ⟨i,before,lt⟩ := lex_lt.mp e
  have bound : i≤a.1 ∧ i≤b.1 := by
    rcases lt_or_gt_of_ne same with h|h
    · have k : i≤a.1 := le_of_not_gt (fun r => (root_fewer ha hb h).ne (before _ r))
      exact ⟨k,k.trans h.le⟩
    have k : i≤b.1 := le_of_not_gt (fun r => (root_fewer hb ha h).ne (before _ r).symm)
    exact ⟨k.trans h.le,k⟩
  refine lex_lt.mpr ⟨i,?_,?_⟩
  · intro k hk
    simp [Pi.add_apply,before k hk,basis,show k≠a.1+x.1 by omega,show k≠b.1+x.1 by omega]
  simpa [basis,show i≠a.1+x.1 by omega,show i≠b.1+x.1 by omega] using lt

def changing (A B : Bag) : Finset Tag :=
  (A+B).toFinset.filter fun a => A.count a≠B.count a

lemma changing_mem {A B : Bag} {a : Tag} : a∈changing A B ↔ A.count a≠B.count a := by
  rw [changing,Finset.mem_filter,Multiset.mem_toFinset]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  by_contra ne
  rw [Multiset.mem_add,not_or] at ne
  exact h ((Multiset.count_eq_zero.mpr ne.1).trans (Multiset.count_eq_zero.mpr ne.2).symm)

lemma active_regular {A B : Bag} (l : Layer j A) (r : Layer j B) (h : a∈changing A B) :
    Pole.Regular j a := (Seat.layer_plus l r) a (Multiset.mem_toFinset.mp (Finset.mem_filter.mp h).1)

lemma first_rank {A B : Bag} (l : Layer j A) (r : Layer j B) (ne : A≠B) :
    ∃ a∈changing A B, ∀ b∈changing A B, b≠a → toLex (ranking a)<toLex (ranking b) := by
  have any : (changing A B).Nonempty := by
    by_contra h
    exact ne (Multiset.ext.mpr fun k => by_contra fun t => h ⟨k,changing_mem.mpr t⟩)
  obtain ⟨a,ha,best⟩ := Finset.exists_min_image _ (fun a => toLex (ranking a)) any
  refine ⟨a,ha,fun b hb diff => lt_of_le_of_ne (best b hb) ?_⟩
  exact fun h => diff (ranking_inj (active_regular l r hb) (active_regular l r ha)
    (toLex_inj.mp h.symm))

end D7.RowRec
