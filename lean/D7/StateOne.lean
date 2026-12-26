import D7.StateSupply

/-!
# Completion when only one centre has positive children

Given the centre labels, the direct lists and the zero rows on
each side, the ordinary cut table recovers the positive children.
The proof needs no ratios of terminal multisets or a separation
criterion for proportional rows.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

structure Fixed (s u : Side) : Prop extends Matched s u where
  directEq : direct s=direct u

variable {s t u w : Side}

lemma Fixed.grid (e : Fixed s u) (L : ℕ) :
    gridLeft L s = gridLeft L u ∧ gridRight L s = gridRight L u := by
  simp only [gridLeft,gridRight,e.directEq,e.head,e.rate,e.dark,and_self]

lemma Fixed.lit_types (a : Fixed s u) (b : Fixed t w) (m : Match s t u w) :
    (positive s + positive t).map childType = (positive u + positive w).map childType := by
  apply m.positive_types
  rw [centres,centres,a.toMatched.centre,b.toMatched.centre]

lemma Fixed.count (a : Fixed s u) : (positive s).card = (positive u).card := by
  have h := a.rate
  rw [effective,effective,a.directEq] at h
  exact Nat.add_left_cancel h

lemma unit_by_total (l : Multiset Tag) : branchUnit l = terminalUnit (l.map Prod.snd).sum := by
  induction l using Multiset.induction_on with
  | empty => simp [branchUnit,terminalUnit,terminalProd]
  | cons j l ih =>
    rw [branchUnit,Multiset.map_cons,Multiset.prod_cons,←branchUnit,ih,
      Multiset.map_cons,Multiset.sum_cons]
    simp [terminalUnit,terminalProd]

lemma Fixed.total (a : Fixed s u) (b : Fixed t w) (m : Match s t u w)
    (hs : positive s=0) : ((positive t).map Prod.snd).sum = ((positive w).map Prod.snd).sum := by
  have h := m.tips
  have hu : positive u=0 := Multiset.card_eq_zero.mp (by rw [←a.count,hs,Multiset.card_zero])
  simp only [terminals,tip_split,hs,hu,a.directEq,a.dark,b.directEq,b.dark,add_right_inj] at h
  exact h

theorem one_positive_recover (m : Match s t u w) (h : bothLit s t)
    (a : Fixed s u) (b : Fixed t w) (hs : positive s = 0) : positive t = positive w := by
  have hu : positive u=0 := Multiset.card_eq_zero.mp (by rw [←a.count,hs,Multiset.card_zero])
  have htypes := a.lit_types b m
  rw [hs,hu,zero_add,zero_add] at htypes
  have hunit : branchUnit (positive t) = branchUnit (positive w) := by
    rw [unit_by_total,unit_by_total,a.total b m hs]
  let L := commonOrder (positive t) (positive w)
  have hall : ∀ j ∈ positive t + positive w, 0 < j.2.card :=
    fun _ hj => (Multiset.mem_add.mp hj).elim positive_size positive_size
  obtain ⟨hl,ht,hw⟩ := order_ok hall
  have e := m.core _ _ _ _ _ (grid_relation L)
  have f (k : ℕ) : supply₀ k s t = supply₀ k u w ∧ supply₁ k s t = supply₁ k u w := by
    simp only [supply₀,supply₁,(a.grid k).1,(a.grid k).2,(b.grid k).1,(b.grid k).2,and_self]
  rw [single_formula L h hs,single_formula L ((recognize m).mp h) hu,
    (f L).1,(f L).2,hunit] at e
  have hn : gridY ≠ 0 := C_ne_zero.mpr X_ne_zero
  have hp : constBi (branchUnit (positive w)) ≠ 0 := by
    rw [unit_by_total]
    exact C_ne_zero.mpr (C_ne_zero.mpr (unit_positive _).ne')
  exact mixture_recover hl ht hw htypes (supplies_nonzero L u w)
    (mul_left_cancel₀ hp (mul_left_cancel₀ hn e))

theorem one_positive_pool (m : Match s t u w) (h : bothLit s t)
    (a : Fixed s u) (b : Fixed t w) (hs : positive s = 0) :
    allChildren s t = allChildren u w := by
  have hu : positive u=0 := Multiset.card_eq_zero.mp (by rw [←a.count,hs,Multiset.card_zero])
  exact combine (by rw [a.dark,b.dark]) (by rw [hs,hu,one_positive_recover m h a b hs])

end D7.State

