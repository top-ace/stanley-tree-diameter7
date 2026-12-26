import D7.ZeroEdgeRecover

/-!
# Positive-branch input for two zero centres

Neighbour types separate direct terminals from actual positive children.
Together with the oriented sizes of the zero children this is exactly
the placement information used by the edge derivative. No row assignment
to an individual positive root is needed.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side}

lemma child_kinds_split (s : Trunk.Side) :
    childKinds s = (widths s).map (fun p => (p,0)) + (positive s).map childType := by
  rw [childKinds,←split_children,Multiset.map_add,widths,Multiset.map_map,Multiset.map_map]
  rfl

lemma actual_neighbours (s : Trunk.Side) :
    (neighbours s).filter (fun k => k.1 ≠ 0) = (positive s).map childType := by
  rw [neighbours_parts,Multiset.filter_add]
  have e : ((direct s).map tipType).filter (fun k => k.1 ≠ 0) = 0 := by
    simp [Multiset.filter_map,tipType]
  rw [e,zero_add]
  apply Multiset.filter_eq_self.mpr
  intro k hk
  obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hk
  exact (State.positive_size hj).ne'

lemma child_kinds_eq (h : widths s=widths u) (e : neighbours s=neighbours u) :
    childKinds s = childKinds u := by
  rw [child_kinds_split,child_kinds_split,h,←actual_neighbours,←actual_neighbours,e]

lemma Aligned.centres (h : Aligned s t u v) :
    centreType s = centreType u ∧ centreType t = centreType v :=
  ⟨Prod.ext h.headA (h.left.1.trans h.right.1.symm),
    Prod.ext h.headB (h.left.2.trans h.right.2.symm)⟩

lemma Aligned.placement (h : Aligned s t u v)
    (a : neighbours s=neighbours u) (b : neighbours t=neighbours v) :
    EdgePlacement s t u v :=
  ⟨h.centres.1,h.centres.2,.inr ⟨child_kinds_eq h.sizesA a,child_kinds_eq h.sizesB b⟩⟩

def BrightGood (s t u v : Trunk.Side) :=
  Deck.Good (Deck.bright s + Deck.bright t) (Deck.bright u + Deck.bright v)

lemma bright_good_swap (h : BrightGood s t v u) : BrightGood s t u v := by
  rw [BrightGood,add_comm (Deck.bright u)]
  exact h

lemma good_from_neighbours (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (a : neighbours s=neighbours u) (b : neighbours t=neighbours v) :
    BrightGood s t u v := by
  refine ⟨?_,positive_edges m (e.placement a b) e.left e.right⟩
  simp only [Multiset.map_add,Deck.bright_types,a,b]

lemma Oriented.good (h : Oriented s t u v) (m : Trunk.Match s t u v) :
    BrightGood s t u v :=
  good_from_neighbours m h.toAligned h.first.1 h.second.1

theorem mixed_good (m : Trunk.Match s t u v) (n : nu s t=2) (h : 2 ≤ countBright s t) :
    BrightGood s t u v := by
  rcases mixed_orientation m n h with e|e
  · exact e.good m
  exact bright_good_swap (e.good (exchange_right m))

lemma real_children (s : Trunk.Side) :
    (Deck.bright s).filter (fun a => a.2 ≠ 0) = positive s := by
  rw [Deck.bright,Multiset.filter_map,Multiset.filter_filter,positive,children,
    Multiset.filter_filter]
  apply congrArg (Multiset.map tag)
  apply Multiset.filter_congr
  intro b _
  exact and_comm

lemma mixed_pool (hz : zeroRows s + zeroRows t = zeroRows u + zeroRows v)
    (he : Deck.bright s + Deck.bright t = Deck.bright u + Deck.bright v) :
    allChildren s t = allChildren u v := by
  apply Trunk.combine hz
  have a := congrArg (Multiset.filter fun p : Tag => p.2 ≠ 0) he
  simpa only [Multiset.filter_add,real_children] using a

theorem mixed_sparse (m : Trunk.Match s t u v) (n : nu s t=2) (h : 2 ≤ countBright s t)
    (few : Deck.Sparse (Deck.bright s + Deck.bright t)) :
    allChildren s t = allChildren u v :=
  mixed_pool (mixed_totals m n h).1 (Deck.sparse_equal (mixed_good m n h) few)

end D7.Zero
