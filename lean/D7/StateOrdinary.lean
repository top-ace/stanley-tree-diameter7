import D7.StateLocal
import D7.WeightedForest

/-!
# The ordinary states of a centre at first order

With x = v = ε each positive child contributes the sum of the
variations of its terminals and of its own selection. A zero child
contributes the value in StateLocal, with a nonzero constant factor.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable (y z g : ℚ)

def denoms (y g : ℚ) (s : Row) := (s.map (normal y g)).prod
def ratios (y g : ℚ) (s : Row) := (s.map (ratio y g)).prod
def costs (s : Side) :=
  labelsAt z (direct s) + ((positive s).map (litScore y z)).sum +
    ((zeroRows s).map (darkScore y z g)).sum

def choiceWeight (s : Side) :=
  y^effective s * z^Trunk.leaves s * ratios y g (widths s)

def varied (s : Side) := upperThree tick tick (fixed y) (fixed z) (flow g 1) s

lemma denoms_pos {y g : ℚ} (hy : 0 < y) (hg : 0 < g) (s : Row) :
    0 < denoms y g s := by
  induction s using Multiset.induction_on with
  | empty => simp [denoms]
  | cons d s ih =>
    rw [denoms,Multiset.map_cons,Multiset.prod_cons,←denoms]
    exact mul_pos (normal_pos hy hg _) ih

lemma varied_zero (hy : 0 < y) (hg : 0 < g) (s : Side) :
    varied y z g s 0 = flow (denoms y g (widths s)) (costs y z g s) := by
  rw [varied,(upper_states _ _ _ _ _ s).1,leftState,ordinaryTerm,terminal_jet]
  have e := funext (lit_jet y z)
  have h := funext (dark_jet y z g hy hg)
  rw [e,h,flow_prod,flow_prod,flow_mul,flow_mul,Multiset.map_const',
    Multiset.prod_replicate,one_pow,one_mul,one_mul,costs,denoms,widths,Multiset.map_map]
  rfl

lemma varied_one (hy : 0 < y) (hg : 0 < g) (s : Side) :
    (varied y z g s 1).fst = denoms y g (widths s) * choiceWeight y z g s := by
  rw [varied,(upper_states _ _ _ _ _ s).2,rightState,ordinaryTerm,terminal_jet,
    fixed_pow,fixed_pow]
  simp only [TrivSqZeroExt.fst_mul,fixed_fst,flow_fst,first_prod,
    lit_jet,dark_selected y z g hy hg,Multiset.map_const',Multiset.prod_replicate,one_pow,
    Multiset.prod_map_mul,choiceWeight,denoms,ratios,widths,Multiset.map_map,Function.comp_def]
  ring

def positiveContribution (s : Side) :=
  costs y z g s + choiceWeight y z g s

lemma varied_positive (hy : 0 < y) (hg : 0 < g) (s : Side) :
    varied y z g s 0 + tick * varied y z g s 1 =
      flow (denoms y g (widths s)) (positiveContribution y z g s) := by
  rw [varied_zero y z g hy hg,tick_increment (denoms_pos hy hg _).ne',
    varied_one y z g hy hg,mul_div_cancel_left₀ _ (denoms_pos hy hg _).ne',positiveContribution]

lemma denoms_add (c d : Row) : denoms y g (c+d) = denoms y g c * denoms y g d := by
  simp [denoms]

lemma ratios_add (c d : Row) : ratios y g (c+d) = ratios y g c * ratios y g d := by
  simp [ratios]

lemma positive_variation (hy : 0 < y) (hg : 0 < g) {s t : Side}
    (hs : Trunk.leaves s ≠ 0) (ht : Trunk.leaves t ≠ 0) :
    perturbed y z g s t = flow (y * denoms y g (widths s + widths t))
      (positiveContribution y z g s + positiveContribution y z g t) := by
  have a : varied y z g s 2 = 0 := no_third _ _ _ _ _ hs
  have b : varied y z g t 2 = 0 := no_third _ _ _ _ _ ht
  change joined tick tick (fixed y) (flow g 1) (varied y z g s) (varied y z g t) = _
  calc
    _ = fixed y * ((varied y z g s 0 + tick * varied y z g s 1) *
        (varied y z g t 0 + tick * varied y z g t 1)) := by
          simp only [joined,Fin.sum_univ_three,vertex,transfer,a,b]
          simp
          ring
    _ = _ := by
      rw [varied_positive y z g hy hg,varied_positive y z g hy hg,fixed,flow_mul,flow_mul,
        zero_add,denoms_add]

end D7.State

