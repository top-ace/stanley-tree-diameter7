import D7.RowRecStarCurve

/-!
# The two limits of the terminal aggregates

Equal width multisets remove every constant label count. After division
by z-1 the unselected contribution at the base point is the ordinary
sum of all the labels. The selected residual needs no division.
-/

noncomputable section
namespace D7.RowRec
open D7.Zero (varY constY RatY varY_ne labelSum phi chosen rowWeight residualSum centreSum)
open Trunk (widths zeroRows)

variable {K : Type} [Field K] (y z : K) {s t u v : Trunk.Side}

def geoLabels (c : Row) := (c.map (geo z)).sum

def geoRows (f : ℕ → K) (s : Trunk.Side) :=
  ((zeroRows s).map fun c => f c.card*geoLabels z c).sum

def widthEval (f : ℕ → K) (s : Trunk.Side) :=
  ((widths s).map fun p => f p*p).sum

def geoChange (s t u v : Trunk.Side) :=
  let f := phi (constY y) (varY K)⁻¹
  geoRows (approaching y) f s + geoRows (approaching y) f t -
    (geoRows (approaching y) f u + geoRows (approaching y) f v)

def rowLoad (s : Trunk.Side) : ℕ := (zeroRows s).sum.sum

def loadGap (K : Type) [Field K] (s t u v : Trunk.Side) : K :=
  (rowLoad s+rowLoad t:K)-(rowLoad u+rowLoad v:K)

lemma geo_label (c : Row) : labelSum z c=c.card+(z-1)*geoLabels z c := by
  induction c using Multiset.induction_on with
  | empty => simp [labelSum,geoLabels]
  | cons i c ih =>
    rw [labelSum,Multiset.map_cons,Multiset.sum_cons,←labelSum,ih,Multiset.card_cons,
      Nat.cast_succ,geoLabels,geoLabels,Multiset.map_cons,Multiset.sum_cons]
    linear_combination -geo_identity z i

lemma geo_row (f : ℕ → K) (s : Trunk.Side) :
    rowWeight z f s=widthEval f s+(z-1)*geoRows z f s := by
  rw [rowWeight,widthEval,widths,Multiset.map_map,geoRows,←Multiset.sum_map_mul_left,
    ←Multiset.sum_map_add]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro c _
  rw [geo_label,Function.comp_apply]
  ring

lemma summed_change (e : StarData s t u v) :
    summedLabels (constY y) (approaching y) (varY K)⁻¹ s t-
      summedLabels (constY y) (approaching y) (varY K)⁻¹ u v=
    varY K*approach y*geoChange y s t u v := by
  simp only [summedLabels,geo_row,widthEval,e.spokes,e.isolates,geoChange]
  rw [show approaching y-1=varY K*approach y by unfold approaching;ring]
  ring

lemma geoLabels_at (c : Row) :
    AtValue 0 (geoLabels (approaching y) c) (c.sum:K) := by
  induction c using Multiset.induction_on with
  | empty => simpa [geoLabels] using at_zero (0:K)
  | cons i c ih =>
    rw [geoLabels,Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,Nat.cast_add]
    exact (geo_at (approaching_at y) i).add ih

lemma geoRows_at (hy : y≠0) (s : Trunk.Side) :
    AtValue 0 (geoRows (approaching y) (phi (constY y) (varY K)⁻¹) s) (rowLoad s:K) := by
  have eq (W : Side) : (W.map fun c => (c.sum:K)).sum=(W.sum.sum:K) := by
    induction W using Multiset.induction_on with
    | empty => simp
    | cons c W ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.sum_cons,Multiset.sum_add,Nat.cast_add]
  rw [rowLoad,←eq]
  apply at_sum
  intro c _
  simpa only [one_mul] using (share_at hy c.card).2.mul (geoLabels_at y c)

lemma geoChange_at (hy : y≠0) (s t u v : Trunk.Side) :
    AtValue 0 (geoChange y s t u v) (loadGap K s t u v) :=
  ((geoRows_at y hy s).add (geoRows_at y hy t)).sub ((geoRows_at y hy u).add (geoRows_at y hy v))

lemma type_at (s : Trunk.Side) :
    AtValue 0 (centreSum (constY y) (approaching y) s) (centreSum y 1 s) := by
  rw [D7.Zero.centre_value,D7.Zero.centre_value]
  exact at_sum _ _ _ fun i _ =>
    ((at_literal _ _).pow i.1).mul ((approaching_at y).pow i.2)

lemma path_label (c : Row) : AtValue 0 (labelSum (approaching y) c) (c.card:K) := by
  have h := at_sum c (fun i => approaching y^i) (fun i => (1:K)^i)
    (fun i _ => (approaching_at _).pow i)
  simpa [labelSum,Multiset.map_const'] using h

lemma gap_limit (hy : y≠0) (reg : ∀ p : ℕ, 0<p → y^p≠1) (s : Trunk.Side) :
    AtValue 0 (rowWeight (approaching y) (D7.Zero.gap (constY y) (varY K)⁻¹) s)
      (widthEval (fun p => 1-D7.Zero.psi y p) s) := by
  rw [widthEval,widths,Multiset.map_map]
  apply at_sum
  intro c hc
  have k := (at_literal 0 y).pow c.card
  have d := k.neg.div ((at_one _).sub k)
    (sub_ne_zero.mpr (reg _ (D7.Zero.zero_row_positive hc)).symm)
  exact ((share_at hy c.card).2.sub d).mul (path_label y c)

lemma residual_at (hy : y≠0) (reg : ∀ p : ℕ, 0<p → y^p≠1) (e : StarData s t u v) :
    AtValue 0 (residualSum (constY y) (approaching y) (varY K)⁻¹ s -
      residualSum (constY y) (approaching y) (varY K)⁻¹ u) (centreSum y 1 s-centreSum y 1 u) := by
  have h := ((type_at y s).sub (gap_limit y hy reg s)).sub
    ((type_at y u).sub (gap_limit y hy reg u))
  rw [widthEval,widthEval,e.spokes,sub_sub_sub_cancel_right] at h
  exact h

end D7.RowRec
