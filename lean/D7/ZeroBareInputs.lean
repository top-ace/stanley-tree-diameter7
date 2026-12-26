import D7.ZeroBareEquation

/-!
# Direct labels and split neighbour types on a single zero star

Unequal centre weights use the polynomial obstruction. Equal weights
require no assignment for the edge calculation; removing the terminal
labels below all children leaves the combined direct terminal list.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side}

lemma record_tips (l : Deck.Bag) : (Deck.edges l).map Prod.snd = (l.map Prod.snd).sum := by
  induction l using Multiset.induction_on with
  | empty => simp [Deck.edges]
  | cons a l ih =>
    rw [←Multiset.singleton_add,Deck.edges_add,Multiset.map_add,ih,
      Multiset.map_add,Multiset.sum_add]
    simp [Deck.edges,Multiset.map_map]

lemma direct_from_edges (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (h : EdgePlacement s t u v) (rows : zeroRows s+zeroRows t=zeroRows u+zeroRows v) :
    direct s + direct t = direct u + direct v := by
  have p := positive_edges m h e.left e.right
  rw [Deck.edges_add,Deck.edges_add,bright_edges,bright_edges,bright_edges,bright_edges] at p
  have q := congrArg (Multiset.map Prod.snd) p
  simp only [Multiset.map_add,record_tips] at q
  have z := congrArg Multiset.sum rows
  rw [Multiset.sum_add,Multiset.sum_add] at z
  have k := m.tips
  simp only [terminals,State.tip_split] at k
  rw [add_add_add_comm,add_add_add_comm (a:=(zeroRows s).sum),
    add_add_add_comm (a:=direct u),add_add_add_comm (a:=(zeroRows u).sum),z,q] at k
  exact add_right_cancel k

lemma same_heads_place (e : Aligned s t u v) (h : degree s=degree t) :
    EdgePlacement s t u v :=
  ⟨e.centres.1,e.centres.2,.inl (Prod.ext h (e.left.1.trans e.left.2.symm))⟩

lemma direct_by_weights (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (le : zeroRows s=zeroRows u) (ri : zeroRows t=zeroRows v)
    (hs : widths s ≠ 0) (ht : widths t=0) :
    direct s + direct t=direct u + direct v := by
  by_cases hd : degree s=degree t
  · exact direct_from_edges m e (same_heads_place e hd) (congrArg₂ (·+·) le ri)
  have eq := star_observed m e le ri ht
  have h := reduced_no_change (widths_positive s) hs (centre_positive m.right) hd eq
  exact RowRec.curve_injective (sub_eq_zero.mp h)

lemma bare_star_neighbours (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (le : zeroRows s=zeroRows u) (ri : zeroRows t=zeroRows v)
    (hs : widths s ≠ 0) (ht : widths t=0) : SideData s u ∧ SideData t v := by
  have h : MixedTotals s t u v := ⟨congrArg₂ (·+·) le ri,direct_by_weights m e le ri hs ht⟩
  have hd : DistinctSides s t := .inr (fun he => hs (he.trans ht))
  exact split_asymmetric m e hd h.combined (h.neighbours_eq m e)

lemma BareStar.oriented (m : BareStar s t u v) (h : 2 ≤ countBright s t) :
    Oriented s t u v := by
  have le := m.rows h
  have ri : zeroRows t=zeroRows v := (State.width_empty m.short).trans (State.width_empty m.short').symm
  have e := m.align_of_row le
  obtain ⟨a,b⟩ := bare_star_neighbours m.compare e le ri m.long m.short
  exact ⟨e,congrArg₂ (·+·) le ri,a,b⟩

end D7.Zero
