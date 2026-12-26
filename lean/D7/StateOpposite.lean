import D7.StateIdentify

/-!
# Full recovery when zero and positive children occupy opposite sides

The assumptions in opposite_children refer only to the first tree.
Either centre may have arbitrarily many direct terminals. Neither
centre degree nor any matching of the child rows is assumed.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable {s t u w : Side}

theorem Unmixed.recover (m : Unmixed s t u w) : allChildren s t = allChildren u w :=
  one_positive_pool m.compare m.lit m.fixed
    ⟨⟨m.other_label,m.rate,m.leftFree.trans m.rightFree.symm⟩,m.direct⟩ m.quiet

theorem opposite_children (m : Match s t u w) (h : bothLit s t)
    (hs : positive s = 0) (ht : zeroRows t = 0) :
    allChildren s t = allChildren u w := by
  have ds : zeroRows s ≠ 0 := by
    intro e
    exact active_free m.left e hs
  rcases single_match m h ds ht with ⟨a,b⟩|⟨a,b⟩
  · exact (single_fixed m h a hs ds ht b).recover
  exact (single_fixed (Zero.exchange_right m) h a hs ds ht b).recover.trans (add_comm _ _)

theorem one_active (m : Match s t u w) (h : bothLit s t)
    (hs : positive s = 0) (ht : positive t ≠ 0)
    (hr : zeroRows t ≠ 0 → 0 < effective s ∧ effective s ≠ effective t) :
    allChildren s t = allChildren u w := by
  by_cases hn : zeroRows t=0
  · exact opposite_children m h hs hn
  have ds : zeroRows s ≠ 0 := fun e => active_free m.left e hs
  have he := Nat.add_pos_right (direct t).card (Multiset.card_pos.mpr ht)
  exact regular_coupled_unique ⟨m,h,(hr hn).1,he,ds,hn⟩ hs ht (hr hn).2

end D7.State

