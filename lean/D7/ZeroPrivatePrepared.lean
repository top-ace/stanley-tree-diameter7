import D7.ZeroPrivateCancel

/-!
# Preparation of all one-zero-centre comparisons without a zero edge

The sole structural assumption on the first tree is that its zero
centre has no zero child. The second tree's shape and the distinction
between a unique zero and several independent zeros follow from the
observations.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side}

theorem Quiet.direct_empty_opposite (e : Quiet s t u v) (ht : zeroRows t≠0)
    (h : State.effective t=0) : direct s=direct u := by
  apply RowRec.curve_injective
  apply polynomial_on_grid
  intro z hz
  have he : terminalSeries 1 z (direct s) = terminalSeries 1 z (direct u) := by
    apply polynomial_on_grid
    intro x hx
    have hp := zero_lt_one.trans hx
    have hq := sub_pos.mpr hz
    have ha : 0<(1+x)/(z-1) := by positivity
    rw [terminal_sample,terminal_sample]
    exact e.direct_samples ht h hp (zero_lt_one.trans hz) ha (mul_div_cancel₀ _ hq.ne')
  have k := congrArg (fun f : R => f.coeff 1) he
  rw [series_linear,series_linear] at k
  exact (value_sample _ _).trans (k.trans (value_sample _ _).symm)

theorem Quiet.prepared (e : Quiet s t u v) : Single.Prepared s t u v := by
  by_cases ht : zeroRows t=0
  · exact e.unique_zero ht
  by_cases h : State.effective t=0
  · exact e.prepared_of_rows ht ((e.row_iff ht).mpr (e.direct_empty_opposite ht h))
  exact e.prepared_regular ht h

theorem single_independent (e : Single.One s t u v) (hs : zeroRows s=0) :
    Single.Prepared s t u v := (quiet_from e hs).prepared

end D7.Zero
