import D7.StateStarInput

/-!
# The first variation with one zero centre

The opposite positive centre is adjacent to the zero centre as well
as to its own zero children. Its selection receives the same factor
ratio/y as any other positive neighbour.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable (y z g : ℚ)

def zeroContribution (s : Side) :=
  bias y g (degree s) +
    (costs y z g s + g*y^degree s * thirdCost y z s) / normal y g (degree s)

def oppositeContribution (s t : Side) :=
  costs y z g t + ratio y g (degree s) * choiceWeight y z g t / y

lemma zero_input (hy : 0 < y) (hg : 0 < g) {s : Side}
    (hs : Trunk.leaves s = 0) (hw : widths s = 0) :
    varied y z g s 0 + tick * varied y z g s 1 + flow g 1 * varied y z g s 2 =
      flow (normal y g (degree s)) (zeroContribution y z g s) := by
  rw [varied_no_dark y z g hy hg hs hw,star_input y z g hy (bright_neighbours hs hw),
    flow_mul,flow_mix (normal_pos hy hg _).ne',zeroContribution,bias,normal]
  congr 1
  rw [←add_div]
  ring_nf

lemma zero_other (hy : 0 < y) (hg : 0 < g) {s : Side}
    (hs : Trunk.leaves s = 0) (hw : widths s = 0) :
    (fixed y * (varied y z g s 0 + tick * varied y z g s 1) + flow g 1 * varied y z g s 2).fst =
      y + g*y^degree s := by
  rw [varied_no_dark y z g hy hg hs hw,star_input y z g hy (bright_neighbours hs hw)]
  simp only [TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,flow_fst,fixed_fst,mul_one]

lemma central_jet (u v : Vector3 Jet) (h : v 2 = 0) :
    joined tick tick (fixed y) (flow g 1) u v =
      fixed y * ((u 0 + tick * u 1 + flow g 1 * u 2) * v 0) +
      tick * ((fixed y * (u 0 + tick * u 1) + flow g 1 * u 2) * v 1) := by
  simp [joined,vertex,transfer,Fin.sum_univ_three,h]
  ring

theorem zero_variation (hy : 0 < y) (hg : 0 < g) {s t : Side}
    (hs : Trunk.leaves s = 0) (hw : widths s = 0) (ht : Trunk.leaves t ≠ 0) :
    perturbed y z g s t =
      flow (y * denoms y g (degree s ::ₘ widths t))
        (zeroContribution y z g s + oppositeContribution y z g s t) := by
  have h : varied y z g t 2 = 0 := no_third _ _ _ _ _ ht
  change joined tick tick (fixed y) (flow g 1) (varied y z g s) (varied y z g t) = _
  have hp := normal_pos hy hg (degree s)
  have hq := denoms_pos hy hg (widths t)
  rw [central_jet y g _ _ h,zero_input y z g hy hg hs hw,varied_zero y z g hy hg,
    fixed,flow_mul,flow_mul,zero_add,tick_increment (mul_pos hy (mul_pos hp hq)).ne',
    TrivSqZeroExt.fst_mul,←fixed,zero_other y z g hy hg hs hw,varied_one y z g hy hg,
    oppositeContribution,ratio]
  have e : denoms y g (degree s ::ₘ widths t) =
      normal y g (degree s) * denoms y g (widths t) := by simp [denoms]
  rw [e]
  congr 1
  field_simp
  ring

lemma independent_weights {s t u w : Side} (m : Match s t u w)
    (hs : Trunk.leaves s ≠ 0) (ht : Trunk.leaves t ≠ 0)
    (hu : Trunk.leaves u = 0) (hd : widths u = 0) (hw : Trunk.leaves w ≠ 0) :
    widths s + widths t = degree u ::ₘ widths w := by
  have h := m.weights
  rw [config_pool,config_pool] at h
  simpa [zside,zhead,hs,ht,hu,hd,hw,Multiset.singleton_add] using h

theorem variation_eq {s t u w : Side} (m : Match s t u w)
    (hs : Trunk.leaves s ≠ 0) (ht : Trunk.leaves t ≠ 0)
    (hu : Trunk.leaves u = 0) (hd : widths u = 0) (hw : Trunk.leaves w ≠ 0)
    (hy : 0 < y) (hg : 0 < g) (he : y+g=z*(1+g)) :
    positiveContribution y z g s + positiveContribution y z g t =
      zeroContribution y z g u + oppositeContribution y z g u w := by
  have eq := perturbed_eq m y z g hg he
  rw [positive_variation y z g hy hg hs ht,zero_variation y z g hy hg hu hd hw] at eq
  exact flow_inj (mul_pos hy (denoms_pos hy hg _)) eq

end D7.State

