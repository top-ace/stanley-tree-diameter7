import D7.ZeroStarRows

/-!
# All one-zero-centre comparisons containing a zero edge

The orientation, neighbours and terminal aggregates are consequences
of the tree comparison. The single-spoke calculation and the separation
of the two row factors complete exactly the interface of Section 12.
-/

noncomputable section
namespace D7.RowRec
open Trunk (zeroRows)

variable {s t u v : Trunk.Side}

theorem star_prepared (e : Single.One s t u v) (hs : zeroRows s≠0) :
    Single.Prepared s t u v := by
  have a := star_data e hs
  by_cases h : 2≤(zeroRows s).card
  · have tips := a.direct_eq h
    obtain ⟨left,right⟩ := D7.Zero.star_rows a h (a.spoke_groups h) a.isolate_groups tips a.near a.far
    exact ⟨left,right,tips,a.near,a.far,a.mark⟩
  have k := Multiset.card_pos.mpr hs
  exact OneSpoke.prepared ⟨a,by omega⟩

end D7.RowRec
