import D7.ZeroBareStarGraph
import D7.PairRecover

/-!
# Two zero centres with no other zero vertex

Orient the centres using the edge weights. When the weights agree the
edge table determines the total of the direct terminal lists. The
quadratic comparison then orients the neighbour types up to reversal,
and the equal-size two-centre reconstruction applies.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

structure EdgePair (s t u v : Trunk.Side) : Prop extends Aligned s t u v where
  compare : Trunk.Match s t u v
  free : widths s=0
  other : widths t=0

variable {s t u v : Trunk.Side}

lemma bare_edge_case (h : BarePair s t) (hs : widths s=0) (ht : widths t=0) :
    configuration s t = .single 0 (degree t) {degree s} := by
  simp [configuration,h.1,h.2,twoHeads,hs,ht]

lemma BareMatch.orient_edge (m : BareMatch s t u v) (hs : widths s=0) (ht : widths t=0) :
    EdgePair s t u v ∨ EdgePair s t v u := by
  have h := m.dark
  simp only [State.width_empty hs,State.width_empty ht,Multiset.card_zero] at h
  have a : widths u=0 := by
    rw [←Multiset.card_eq_zero,zero_widths]
    omega
  have b : widths v=0 := by
    rw [←Multiset.card_eq_zero,zero_widths]
    omega
  have k := m.compare.weighted
  rw [bare_edge_case m.first hs ht,bare_edge_case m.second a b,same] at k
  rcases k.2 with ⟨l,r⟩|⟨l,r⟩
  · exact .inl ⟨⟨m.first,m.second,Multiset.singleton_inj.mp r,l,hs.trans a.symm,ht.trans b.symm⟩,
      m.compare,hs,ht⟩
  exact .inr ⟨⟨m.first,m.second.symm,Multiset.singleton_inj.mp l,(Multiset.singleton_inj.mp r).symm,
    hs.trans b.symm,ht.trans a.symm⟩,exchange_right m.compare,hs,ht⟩

lemma EdgePair.free' (m : EdgePair s t u v) : widths u=0 := m.sizesA.symm.trans m.free
lemma EdgePair.other' (m : EdgePair s t u v) : widths v=0 := m.sizesB.symm.trans m.other

lemma EdgePair.flip (m : EdgePair s t u v) : EdgePair t s v u :=
  ⟨⟨m.left.symm,m.right.symm,m.headB,m.headA,m.sizesB,m.sizesA⟩,
    exchange_left (exchange_right m.compare),m.other,m.free⟩

lemma EdgePair.inverse (m : EdgePair s t u v) : EdgePair u v s t :=
  ⟨⟨m.right,m.left,m.headA.symm,m.headB.symm,m.sizesA.symm,m.sizesB.symm⟩,
    m.compare.symm,m.free',m.other'⟩

lemma EdgePair.no_dark (m : EdgePair s t u v) :
    zeroRows s=zeroRows u ∧ zeroRows t=zeroRows v :=
  ⟨(State.width_empty m.free).trans (State.width_empty m.free').symm,
    (State.width_empty m.other).trans (State.width_empty m.other').symm⟩

lemma edge_count (h : widths s=0) : (Deck.bright s).card=degree s := by
  have e := congrArg Multiset.card (Deck.bright_types s)
  rw [Multiset.card_map,neighbours_card,h,Multiset.card_zero,Nat.sub_zero] at e
  exact e

lemma empty_finish (m : EdgePair s t u v) (e : Oriented s t u v)
    (a : degree s ≠ degree t → Deck.Good (Deck.bright s) (Deck.bright u)) :
    allChildren s t=allChildren u v := by
  have l : Seat.Fixed s u := ⟨m.left.1.trans m.right.1.symm,m.no_dark.1⟩
  have r : Seat.Fixed t v := ⟨m.left.2.trans m.right.2.symm,m.no_dark.2⟩
  apply Seat.empty_children m.compare l r ⟨m.left.1,State.width_empty m.free⟩
    ⟨m.left.2,State.width_empty m.other⟩ (e.good m.compare) e.first.1 e.second.1
  rw [edge_count m.free,edge_count m.other]
  exact a

theorem EdgePair.equal_degree (m : EdgePair s t u v) (d : degree s=degree t) :
    allChildren s t=allChildren u v := by
  have rows := congrArg₂ (·+·) m.no_dark.1 m.no_dark.2
  have h := direct_from_edges m.compare m.toAligned (same_heads_place m.toAligned d) rows
  rcases orient_from_totals m.compare m.toAligned ⟨rows,h⟩ with e|e
  · exact empty_finish m e (fun ne => (ne d).elim)
  have n : EdgePair s t v u := ⟨e.toAligned,exchange_right m.compare,m.free,m.other⟩
  rw [show allChildren u v=allChildren v u from add_comm _ _]
  exact empty_finish n e (fun ne => (ne d).elim)

end D7.Zero
