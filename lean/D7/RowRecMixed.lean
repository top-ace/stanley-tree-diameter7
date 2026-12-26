import D7.RowRecAllocated

/-!
# Inputs to the positive-branch argument for a mixed double star

Align by zero rows. Equal collections permit alignment by positive
types as well. If the reciprocal sums differ, then the two profiles
are different, so every positive aggregate is separately aligned.
No relative orientation of the two type lists is required when the
zero collections differ but their reciprocal sums agree.
-/

noncomputable section
namespace D7.RowRec
open Trunk (zeroRows widths nu leaves)
open D7.Zero (Oriented countBright neighbours)
open Deck (bright Good)

structure MixedData (s t u v : Trunk.Side) : Prop where
  trees : Trunk.Match s t u v
  bare : leaves s=0 ∧ leaves t=0
  left : Seat.Fixed s u
  right : Seat.Fixed t v
  nonempty : zeroRows s≠0 ∧ zeroRows t≠0
  total : Good (Seat.all s t) (Seat.all u v)
  types : zeroRows s=zeroRows t → neighbours s=neighbours u ∧ neighbours t=neighbours v
  separated : widths s≠widths t → Good (bright s) (bright u) ∧ Good (bright t) (bright v)

variable {s t u v : Trunk.Side}

lemma MixedData.ready (e : MixedData s t u v) : Seat.Ready s ∧ Seat.Ready t :=
  ⟨.inr e.nonempty.1,.inr e.nonempty.2⟩

lemma MixedData.aggregate (e : MixedData s t u v)
    (hne : weight (profile (zeroRows s))≠weight (profile (zeroRows t))) :
    Good (bright s) (bright u) ∧ Good (bright t) (bright v) :=
  e.separated (fun eq => hne (congrArg weight eq))

lemma MixedData.common (e : MixedData s t u v) (same : zeroRows s=zeroRows t) :
    Seat.Fixed s t ∧ Seat.Fixed s v ∧ neighbours s=neighbours u :=
  ⟨⟨e.bare.1.trans e.bare.2.symm,same⟩,
    ⟨(e.bare.1.trans e.bare.2.symm).trans e.right.1,same.trans e.right.2⟩,(e.types same).1⟩

lemma mixed_direct (m : Trunk.Match s t u v) (n : nu s t=2) (o : Oriented s t u v)
    (l : zeroRows s=zeroRows u) (r : zeroRows t=zeroRows v) : MixedData s t u v := by
  obtain ⟨a,b⟩ := two_nonempty n
  exact ⟨m,o.left,⟨o.left.1.trans o.right.1.symm,l⟩,⟨o.left.2.trans o.right.2.symm,r⟩,
    ⟨Multiset.card_pos.mp a,Multiset.card_pos.mp b⟩,o.good m,fun _ => ⟨o.first.1,o.second.1⟩,
    side_aggregates m o l r⟩

lemma mixed_order (m : Trunk.Match s t u v) (n : nu s t=2) (o : Oriented s t u v) :
    MixedData s t u v ∨ MixedData s t v u := by
  rcases oriented_placement m n o with ⟨l,r⟩|⟨h,l,r⟩
  · exact .inl (mixed_direct m n o l r)
  by_cases eq : zeroRows s=zeroRows t
  · exact .inl (mixed_direct m n o (eq.trans r) (eq.symm.trans l))
  obtain ⟨a,b⟩ := two_nonempty n
  refine .inr ⟨D7.Zero.exchange_right m,o.left,⟨o.left.1.trans o.right.2.symm,l⟩,
    ⟨o.left.2.trans o.right.1.symm,r⟩,⟨Multiset.card_pos.mp a,Multiset.card_pos.mp b⟩,
    ?_,fun k => (eq k).elim,fun k => (k h).elim⟩
  exact D7.Zero.bright_good_swap (o.good m)

theorem mixed_inputs (m : Trunk.Match s t u v) (n : nu s t=2) (h : 2≤countBright s t) :
    MixedData s t u v ∨ MixedData s t v u := by
  rcases D7.Zero.mixed_orientation m n h with o|o
  · exact mixed_order m n o
  exact (mixed_order (D7.Zero.exchange_right m) n o).symm

end D7.RowRec
