import D7.ZeroFlipTotals
import D7.ZeroSplitSecond

/-!
# Size classes and split neighbour totals with two or more positive children

The entire zero-row union supplies both moments needed by the symmetric
case of the incidence calculation. The resulting orientation places the
two centres, all child sizes and every type of positive neighbour.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side}

structure Oriented (s t u v : Trunk.Side) : Prop extends Aligned s t u v where
  rows : zeroRows s + zeroRows t = zeroRows u + zeroRows v
  first : SideData s u
  second : SideData t v

lemma MixedTotals.reverse (e : MixedTotals s t u v) : MixedTotals s t v u :=
  mixed_totals_swap_right e

lemma MixedTotals.combined (e : MixedTotals s t u v) : Combined s t u v := by
  intro p
  rw [e.1]

lemma MixedTotals.squares (e : MixedTotals s t u v) : CombinedSquares s t u v := by
  intro p
  rw [e.1]

lemma MixedTotals.neighbours_eq (e : MixedTotals s t u v) (m : Trunk.Match s t u v)
    (h : Aligned s t u v) : neighbours s + neighbours t = neighbours u + neighbours v := by
  have k := m.positive_types (aligned_centres h)
  rw [neighbours_parts,neighbours_parts,neighbours_parts,neighbours_parts,
    add_add_add_comm,add_add_add_comm (b:=(positive u).map childType),
    ←Multiset.map_add,←Multiset.map_add,←Multiset.map_add,←Multiset.map_add,e.2,k]

lemma aligned_flip (e : Aligned s t u v) (h : Twin s t) : Aligned s t v u :=
  ⟨e.left,e.right.symm,h.1.trans e.headB,h.1.symm.trans e.headA,
    h.2.trans e.sizesB,h.2.symm.trans e.sizesA⟩

lemma orient_from_totals (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (h : MixedTotals s t u v) : Oriented s t u v ∨ Oriented s t v u := by
  have k := h.neighbours_eq m e
  by_cases ht : Twin s t
  · rcases split_symmetric m e ht h.combined h.squares k with ⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨e,h.1,a,b⟩
    exact .inr ⟨aligned_flip e ht,h.reverse.1,a,b⟩
  have hd : DistinctSides s t := by
    unfold Twin at ht
    unfold DistinctSides
    tauto
  obtain ⟨a,b⟩ := split_asymmetric m e hd h.combined k
  exact .inl ⟨e,h.1,a,b⟩

theorem mixed_orientation (m : Trunk.Match s t u v) (n : nu s t=2) (h : 2 ≤ countBright s t) :
    Oriented s t u v ∨ Oriented s t v u := by
  have k := mixed_totals m n h
  rcases align_from_double m n with e|e
  · exact orient_from_totals m e k
  exact (orient_from_totals (exchange_right m) e k.reverse).symm

lemma Oriented.bright_types (e : Oriented s t u v) :
    (Deck.bright s + Deck.bright t).map childType = (Deck.bright u + Deck.bright v).map childType := by
  simp only [Multiset.map_add,Deck.bright_types,e.first.1,e.second.1]

end D7.Zero
