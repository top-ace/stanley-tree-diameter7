import D7.ZeroStarVariation
import D7.RowRecStarMoments

/-!
# Separating all zero rows of a star with at least two spokes

At positive effective degree the reversed products distinguish the
rows directly. In the remaining case the isolate square sums recover
the entire opposite side. The next reversed coefficient recovers the
last star moment, including for a constant spoke width.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side}

theorem Spoked.rows (e : Spoked s t u v) :
    zeroRows s=zeroRows u ∧ zeroRows t=zeroRows v := by
  by_cases h : positive s≠0 ∨ State.effective t≠0
  · exact e.nonempty h
  push Not at h
  obtain ⟨hp,ht⟩ := h
  have right := e.isolates_eq hp ht
  have g := e.remaining_G ht right
  refine ⟨RowRec.star_moments _ _ e.count e.many g ?_,right⟩
  intro z hz
  exact e.still_variation z hp ht right hz
    (RowRec.star_darks z (reversedParam z) _ _ e.count e.many g)

theorem star_rows (e : RowRec.StarData s t u v) (h : 2≤(zeroRows s).card)
    (bs : ∀ p, bucket s p=bucket u p) (bt : ∀ p, bucket t p=bucket v p)
    (tips : direct s=direct u)
    (near : centreType t ::ₘ childKinds s=centreType v ::ₘ childKinds u)
    (far : childKinds t=childKinds v) :
    zeroRows s=zeroRows u ∧ zeroRows t=zeroRows v :=
  Spoked.rows ⟨e,h,bs,bt,tips,near,far⟩

end D7.Zero
